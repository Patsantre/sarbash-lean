import MixEPlan
set_option autoImplicit false
namespace Mixed.E
open Life Life.Model Life.Ledger

def payment (l : Line) : Nat :=
  match l.flow with
  | .reimbursement .. => l.amount
  | _ => 0

theorem totalPlus (xs : List Line) (f g : Line → Money) :
    total (fun l => f l + g l) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons l xs ih => simp only [total,ih,Money]; omega

theorem transpose (xs ys : List Line) (f : Line → Line → Money) :
    total (fun x => total (f x) ys) xs =
      total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [total,Nat.zero_add] at *
      exact ih
  | cons x xs ih =>
    simp only [total,ih]
    exact (totalPlus ys (f x) (fun y => total (fun a => f a y) xs)).symm

theorem rowSum {p : Rules} {b : Book} (st : State p b) {l : Line} (mem : l ∈ b.entries) :
    total (fun x => l.reimbursed x.event.id .credited) b.entries = payment l := by
  cases f : l.flow <;> simp only [payment,Line.reimbursed,f]
  case reimbursement i q d s =>
    have paid : Paid b i q := ⟨_,mem,_,_,f⟩
    have eq := st.credit i q paid
    obtain ⟨_,r⟩ := st.settled i q paid
    obtain ⟨⟨_,hit,_⟩,_⟩ := (query_iff st.sound.balance).mp r
    have occ := (occurrences_pos i b.ids).mpr (inBook hit)
    have one := st.sound.once i
    have count : occurrences i b.ids = 1 := by omega
    have aux (xs : List Line) :
        total (fun x => if (i,q.pool) = (x.event.id,Pool.credited) then l.amount else 0) xs =
        occurrences i ((xs.map Line.event).map Event.id) * l.amount := by
      induction xs with
      | nil => simp [occurrences,total]
      | cons x xs ih =>
        rw [total,ih,List.map_cons,List.map_cons,occurrences,Nat.add_mul]
        by_cases e : x.event.id = i <;> simp [eq,e,Ne.symm]
    rw [aux,show occurrences i ((b.entries.map Line.event).map Event.id) = 1 from count,Nat.one_mul]
  all_goals
    generalize b.entries = ls
    induction ls with
    | nil => rfl
    | cons _ _ ih => simp [total,ih]

theorem totalEq {xs : List Line} {f g : Line → Nat}
    (eq : ∀ x ∈ xs, f x = g x) : total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total,total,eq _ (List.mem_cons_self ..),ih (fun l m => eq l (List.mem_cons_of_mem _ m))]


theorem actuallyPaid {p : Rules} {b : Book} (st : State p b) :
    total (fun l => b.reimbursed l.event.id .credited) b.entries = total payment b.entries := by
  rw [show (fun l : Line => b.reimbursed l.event.id .credited) =
      (fun x => total (fun l => l.reimbursed x.event.id .credited) b.entries) from rfl,
    transpose b.entries b.entries (fun x l => l.reimbursed x.event.id .credited)]
  exact totalEq (fun _ m => rowSum st m)

theorem unreturned {p : Rules} {b : Book} (st : State p b) (i : EventId) :
    b.reimbursed i .excess = 0 :=
  noPay (fun q paid eq => by rw [st.credit i q paid] at eq; contradiction)



def outstanding (p : Rules) (b : Book) (π : Plan) (k : Pool) (l : Line) : Nat :=
  match π l.event.id k with
  | none => 0
  | some q => match query p b l.event.id q with
    | .ok c => c.due
    | .error _ => 0

def reserved (p : Rules) (b : Book) (π : Plan) (k : Pool) :=
  total (outstanding p b π k) b.entries

theorem individual {p : Rules} {b : Book} {a : Allows} {π : Plan}
    (st : State p b) (ok : Consistent p a b π) (k : Pool) {l : Line} (mem : l ∈ b.entries) :
    outstanding p b π k l + b.reimbursed l.event.id k ≤ value l k := by
  have hit := (uniqueLine st.sound.once mem).1
  cases pick : π l.event.id k with
  | none =>
    have z := noPay (b := b) (i := l.event.id) (k := k) (fun q h eq => by
      have sel := ok.paid _ _ h
      rw [eq,pick] at sel; contradiction)
    simp [outstanding,pick,z]
  | some q =>
    obtain ⟨pool,_,c,h,_⟩ := fixed st ok hit pick
    obtain ⟨⟨l',hit',_,ex⟩,_,le,_,_,rec⟩ := (query_iff st.sound.balance).mp h
    cases Option.some.inj (hit'.symm.trans hit)
    have bound := expense_le ex
    rw [pool] at bound le rec
    simp only [outstanding,pick,h,Claim.due,rec,Nat.sub_add_cancel le]
    exact bound

structure Resources (p : Rules) (b : Book) (π : Plan) : Prop where
  entries : ∀ l ∈ b.entries, ∀ k,
    outstanding p b π k l + b.reimbursed l.event.id k ≤ value l k
  perID : ∀ l ∈ b.entries, outstanding p b π .credited l + b.reimbursed l.event.id .credited +
    outstanding p b π .excess l ≤ l.received
  recorded : total (fun l => b.reimbursed l.event.id .credited) b.entries = total payment b.entries
  paidBack : ∀ i, b.reimbursed i .excess = 0
  credited : reserved p b π .credited + total payment b.entries ≤ b.credited
  principal : b.remaining + reserved p b π .credited + total payment b.entries ≤ b.terms.principal
  excess : reserved p b π .excess ≤ b.excess
  together : reserved p b π .credited + total payment b.entries + reserved p b π .excess ≤
    b.cash + b.offset

theorem resources {p : Rules} {b : Book} {a : Allows} {π : Plan}
    (st : State p b) (ok : Consistent p a b π) : Resources p b π := by
  have whole (l : Line) (mem : l ∈ b.entries) :
      outstanding p b π .excess l ≤ l.excess := by
    have le := individual st ok .excess mem
    rw [unreturned st,Nat.add_zero] at le
    exact le
  have credit : reserved p b π .credited + total payment b.entries ≤ b.credited := by
    rw [reserved,← actuallyPaid st,← totalPlus]
    exact Compare.D.totalLe _ (fun _ mem => individual st ok .credited mem)
  have extra : reserved p b π .excess ≤ b.excess := Compare.D.totalLe _ whole
  have bal := st.sound.balance
  refine ⟨fun _ mem k => individual st ok k mem,?_,actuallyPaid st,unreturned st,credit,?_,extra,?_⟩
  · intro l mem
    rw [← (line_bounds l).2.1]
    exact Nat.add_le_add (individual st ok .credited mem) (whole l mem)
  · rw [Nat.add_assoc,← bal.allocation]
    exact Nat.add_le_add_left credit _
  · rw [bal.receipts,← bal.partition]
    exact Nat.add_le_add credit extra

end Mixed.E
