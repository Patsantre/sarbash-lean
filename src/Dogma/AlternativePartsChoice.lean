import Dogma.AlternativeParts



set_option autoImplicit false
namespace Dogma.Alternative.Parts

variable (r : Rules)



def race (t : Moment) : Window :=
  ⟨t,fun m => beforeChoice r.view.reading r.a m == r.a.d⟩

theorem race_iff (t m) (ok : Admissible r.a) :
    (race r t).allows m = true ↔
    (m.through r.a.deadline = true ∧ Holder r.view.reading r.a r.a.d) ∨
    (r.a.deadline.earlier m = true ∧ ¬ Holder r.view.reading r.a r.a.d) := by
  simp [race,transfer,Ne.symm ok.1]




def ordinary (x : Event) (t : Moment) : Window :=
  match x.what.way with
  | .conduct _ => ⟨t,fun m => x.time.earlier m || (race r t).allows m⟩
  | _ => ⟨t,x.time.through⟩

theorem ordinary_stop (x t) : (ordinary r x t).stop = t := by
  unfold ordinary
  cases x.what.way <;> rfl

theorem byWords (x t m) (said : ¬∃ d, x.what.way = .conduct d) :
    (ordinary r x t).allows m = true ↔ x.time.through m = true := by
  cases h : x.what.way <;> simp [ordinary,h] at said ⊢

theorem byConduct (x d t m) (way : x.what.way = .conduct d) :
    (ordinary r x t).allows m = true ↔
    x.time.earlier m = true ∨ beforeChoice r.view.reading r.a m = r.a.d := by
  simp [ordinary,way,race]



def candidate (xs : List Event) (x : Event) : Bool :=
  match x.what.way with
  | .conduct d =>
    let i := x.what.act
    let ps := book r i (race r x.time) 0 xs
    choice r.a 1 [i] && x.what.actor == r.a.d && (race r x.time).allows x.time &&
    decide (delivery x d ∈ ps) &&
    (r.trigger == .first || decide (i.units ≤ volume (owes r.a i) x.time ps))
  | _ => can r.view r.a x.time x

def Eligible (xs : List Event) (x : Event) : Prop :=
  match x.what.way with
  | .conduct d =>
    Admissible r.a ∧ x.what.act ∈ r.a.acts ∧ x.what.actor = r.a.d ∧
    beforeChoice r.view.reading r.a x.time = r.a.d ∧
    ∃ ps, Register r x.what.act (race r x.time) 0 xs ps ∧ delivery x d ∈ ps ∧
      (r.trigger = .first ∨
        ∃ n, Received (owes r.a x.what.act) x.time ps n ∧ x.what.act.units ≤ n)
  | _ => Effective r.view r.a x.time x

theorem candidate_iff (xs x) : candidate r xs x = true ↔ Eligible r xs x := by
  cases h : x.what.way <;>
    simp [candidate,Eligible,h,one,can_iff,← book_iff,← received_iff,and_assoc,race]

def Wins (xs : List Event) (x : Event) : Prop :=
  x ∈ xs ∧ Eligible r xs x ∧
  ∀ y ∈ xs, Eligible r xs y → x.time.through y.time = true

def winner (xs : List Event) := xs.find? (candidate r xs)

theorem winner_iff (xs x) (ord : Trace.Admissible xs) :
    winner r xs = some x ↔ Wins r xs x := by
  simp only [winner,Trace.earliest _ _ _ ord,Trace.First,Wins,candidate_iff]

theorem nobody (xs) :
    winner r xs = none ↔ ∀ x ∈ xs, ¬ Eligible r xs x := by
  simp only [winner,Trace.missing,Ne,candidate_iff]

theorem single (xs x y) (ord : Trace.Admissible xs) (a : Wins r xs x) (b : Wins r xs y) :
    x = y :=
  Option.some.inj (((winner_iff r xs x ord).mpr a).symm.trans ((winner_iff r xs y ord).mpr b))

theorem authorized (xs x) (yes : Eligible r xs x) :
    x.what.actor = beforeChoice r.view.reading r.a x.time ∧ x.what.act ∈ r.a.acts := by
  cases h : x.what.way <;> simp only [Eligible,h] at yes
  · exact ⟨yes.2.2.2.2.1,yes.2.2.2.2.2.2.1⟩
  · exact ⟨yes.2.2.2.2.1,yes.2.2.2.2.2.2.1⟩
  · exact ⟨yes.2.2.1.trans yes.2.2.2.1.symm,yes.2.1⟩

theorem candidate_stable (xs ys x)
    (later : ∀ y ∈ ys, x.time.earlier y.time = true) :
    candidate r (xs ++ ys) x = candidate r xs x := by
  have eq := appendLater r x.what.act (race r x.time) 0 xs ys later
  simp [candidate,eq]



theorem irrevocable (xs ys x) (was : winner r xs = some x)
    (later : ∀ a ∈ xs, ∀ b ∈ ys, a.time.earlier b.time = true) :
    winner r (xs ++ ys) = some x := by
  have same : xs.find? (candidate r (xs ++ ys)) = xs.find? (candidate r xs) := by
    suffices aux : ∀ zs : List Event, (∀ z ∈ zs, z ∈ xs) →
        zs.find? (candidate r (xs ++ ys)) = zs.find? (candidate r xs) from
      aux xs (fun _ h => h)
    intro zs
    induction zs with
    | nil => intro _; rfl
    | cons z zs ih =>
      intro h
      rw [List.find?_cons,List.find?_cons,candidate_stable r xs ys z (later _ (h _ (by simp))),
          ih (fun a m => h a (List.mem_cons_of_mem _ m))]
  exact Many.persists _ _ _ _ (same.trans was)



theorem retained (xs x d t) (ord : Trace.Admissible xs) (yes : Eligible r xs x)
    (way : x.what.way = .conduct d) (seen : x.time.through t = true) :
    ∃ ps qs, Register r x.what.act (race r x.time) 0 xs ps ∧ delivery x d ∈ ps ∧
      book r x.what.act (ordinary r x t) 0 xs = ps ++ qs ∧
      (r.trigger = .completion → x.what.act.units ≤ amount ps) := by
  simp only [Eligible,way] at yes
  obtain ⟨_,_,_,_,ps,pre,mem,lev⟩ := yes
  have same : ∀ m, m.through (race r x.time).stop = true →
      (race r x.time).allows m = (ordinary r x t).allows m := by
    intro m e
    change m.through x.time = true at e
    have f : x.time.earlier m = false := by
      apply Bool.eq_false_iff.mpr
      intro z
      simp only [Moment.through_iff,Moment.before_iff] at e z
      omega
    simp [ordinary,way,f,race]
  obtain ⟨qs,eq⟩ := extend r x.what.act (race r x.time) (ordinary r x t) 0 xs ord
    (by rw [ordinary_stop]; exact seen) same
  rw [(book_iff ..).mpr pre] at eq
  refine ⟨ps,qs,pre,mem,eq,?_⟩
  intro h
  rcases lev with h' | ⟨n,paid,ge⟩
  · rw [h] at h'; contradiction
  · have e := (exactVolume _ _ _ pre).1
    change volume _ x.time ps = _ at e
    rw [(received_iff ..).mpr paid] at e
    exact e ▸ ge

theorem complete (xs x d t) (ord : Trace.Admissible xs) (yes : Eligible r xs x)
    (way : x.what.way = .conduct d) (seen : x.time.through t = true)
    (endOnly : r.trigger = .completion) :
    x.what.act.units ≤ volume (owes r.a x.what.act) t
        (book r x.what.act (ordinary r x t) 0 xs) := by
  obtain ⟨ps,qs,_,_,eq,b⟩ := retained r xs x d t ord yes way seen
  have v := (exactVolume _ _ _ (registered r x.what.act (ordinary r x t) 0 xs)).1
  rw [ordinary_stop] at v
  rw [v,eq,amount_append]
  exact Nat.le_trans (b endOnly) (Nat.le_add_right ..)


private theorem narrow {i n ys ps t u}
    (rows : Register r i (race r t) n ys ps) (le : u.through t = true)
    (bound : ∀ p ∈ ps, p.time.through u = true) :
    Register r i (race r u) n ys ps := by
  induction rows with
  | nil => exact .nil _
  | @enter n x xs p ps g _ ih =>
    have e := (posted_facts _ _ _ g).2.1
    have k := bound p (List.mem_cons_self ..)
    rw [e] at k
    exact .enter ⟨g.1,k,g.2.2⟩ (ih (fun q j => bound q (List.mem_cons_of_mem _ j)))
  | skip no _ ih =>
    refine .skip ?_ (ih bound)
    rintro ⟨p,g⟩
    exact no ⟨p,g.1,Moment.inclusive g.2.1 le,g.2.2⟩

private theorem latest {ps : Receipts} (ord : Trace.Admissible ps) (ne : ps ≠ []) :
    ∃ p ∈ ps, ∀ q ∈ ps, q.time.through p.time = true := by
  induction ord with
  | nil => contradiction
  | cons p ps _ sep ih =>
    by_cases empty : ps = []
    · subst ps
      exact ⟨p,by simp,by simp [Moment.through]⟩
    obtain ⟨q,m,k⟩ := ih empty
    refine ⟨q,List.mem_cons_of_mem _ m,?_⟩
    intro a h
    rcases List.mem_cons.mp h with rfl|j
    · have l := (sep q m).2
      rw [Moment.through_iff]
      omega
    · exact k a j



theorem reaches {i t ys ps} (ok : Admissible r.a) (act : i ∈ r.a.acts)
    (ord : Trace.Admissible ys) (rows : Register r i (race r t) 0 ys ps)
    (enough : i.units ≤ volume (owes r.a i) t ps) :
    ∃ x ∈ ys, Eligible r ys x := by
  have pos := ok.2.2.2.2.1 i act
  have ne : ps ≠ [] := by
    rintro rfl
    rw [volume] at enough
    omega
  obtain ⟨p,m,b⟩ := latest (ordered _ _ _ rows ord) ne
  obtain ⟨x,j,k,g⟩ := origin _ _ _ rows m
  rw [(posted_facts _ _ _ g).2.1] at b
  have short := narrow r rows g.2.1 b
  have v := (exactVolume _ _ _ rows).1
  change volume _ t ps = _ at v
  rw [v] at enough
  obtain ⟨_,_,owner,_,who,rfl,_,_,d,w,rfl⟩ := g
  refine ⟨x,j,?_⟩
  simp only [Eligible,w]
  exact ⟨ok,act,who,by simpa [race] using owner,_,short,m,
    Or.inr ⟨_,(received_iff ..).mp (exactVolume _ _ _ short).1,enough⟩⟩

theorem sameWindow (i t ys x) (way : ∃ d, x.what.way = .conduct d)
    (held : ∀ y ∈ ys, beforeChoice r.view.reading r.a y.time = r.a.d) :
    book r i (ordinary r x t) 0 ys = book r i (race r t) 0 ys := by
  obtain ⟨d,w⟩ := way
  suffices k : ∀ n, book r i (ordinary r x t) n ys = book r i (race r t) n ys from k 0
  induction ys with
  | nil => intro _; rfl
  | cons y ys ih =>
    intro n
    have h := held y (List.mem_cons_self ..)
    have e : post r i (ordinary r x t) n y = post r i (race r t) n y := by
      simp [post,ordinary,w,race,h]
    have tail := ih (fun z j => held z (List.mem_cons_of_mem _ j))
    rw [book,book,e]
    cases post r i (race r t) n y <;> simp only [tail]

end Dogma.Alternative.Parts
