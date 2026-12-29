import MixBBalance

set_option autoImplicit false
namespace Mixed.B
open Life Life.Model Life.Ledger

variable {t : Terms} {p : Rules} {b v : Book} {e : Event} {f : Flow}
  {xs ys : List Event} {n w : Nat}


def contract (t : Terms) (xs : List Event) :=
  Surety.pick (Surety.readPolicy t.original) xs

def limit (t : Terms) (xs : List Event) : Nat :=
  ((contract t xs).map Surety.Contract.limit).getD 0

theorem contract_extend {s : Surety.Contract} (found : contract t xs = some s)
    (ys : List Event) : contract t (xs ++ ys) = some s := by
  unfold contract at *
  induction xs with
  | nil => contradiction
  | cons e es ih =>
    rw [Surety.pick] at found
    rw [List.cons_append,Surety.pick]
    cases h : Surety.readPolicy t.original e <;> rw [h] at found
    · exact ih found
    · exact found

theorem limit_mono (t : Terms) (xs ys : List Event) : limit t xs ≤ limit t (xs ++ ys) := by
  unfold limit
  cases c : contract t xs with
  | none => exact Nat.zero_le _
  | some s => rw [contract_extend c];exact Nat.le_refl _

structure Funding (t : Terms) (b : Book) : Prop where
  one : b.creditedBy .surety = b.suretyFor t.original + b.suretyFor t.incoming
  bound : b.creditedBy .surety ≤ limit t b.events

theorem in_force (paid : Outside t p b e t.surety w n)
    (view : visible (priorHistory t b e) = b.events) :
    ∃ s, contract t b.events = some s ∧ s.issued ∈ b.events ∧
      s.issued.fact = .security t.original s.limit s.subsidiary ∧
      min b.remaining n ≤ s.limit - b.creditedBy .surety := by
  obtain ⟨k,ins⟩ := paid.party
  unfold Compare.B.Payer at ins
  rw [if_pos (show t.surety = (priorHistory t b e).terms.surety from rfl)] at ins
  obtain ⟨frame,s,x,m,valid,pol,_,target,_,val,room⟩ := ins
  let h := priorHistory t b e
  let z := facts h p b false
  let r := Surety.report h z frame
  have eval : Surety.evaluate h z = .ok r := by
    change Surety.validate h z = .ok frame at valid
    rw [Surety.evaluate,valid]
  have atSide : x = r.original ∨ x = r.incoming := by
    change side r w = some x at target
    unfold side at target
    split at target
    · exact .inl (Option.some.inj target).symm
    split at target
    · exact .inr (Option.some.inj target).symm
    contradiction
  have bound := (Surety.amountBoundIncludingZero (u := b.creditedBy .surety)
    (m := b.remaining) eval atSide val pol rfl rfl).2
  change Surety.policy (priorHistory t b e) = some s at pol
  obtain ⟨mem,fact⟩ := Surety.policySource pol
  unfold Surety.policy at pol
  rw [view] at mem pol
  exact ⟨s,pol,mem,fact,by rw [Nat.min_comm];exact Nat.le_trans room bound⟩

theorem by_target (d : Timeline.Distinct t) (row : Timeline.GoodAt t b.events e)
    (cl : classify t (qualify p) b e = .ok f)
    (hf : checkFlow b ⟨e,b.remaining,f⟩ = none) (prev : Funding t b) :
    (b.post e f).creditedBy .surety =
    (b.post e f).suretyFor t.original + (b.post e f).suretyFor t.incoming := by
  let l : Line := ⟨e,b.remaining,f⟩
  have tag := posted cl hf
  have delta (who : Person) : (b.post e f).suretyFor who = b.suretyFor who +
      (match e.fact with
       | .paid _ _ k _ => if k = who then l.creditedBy .surety else 0
       | _ => 0) := by
    simp [Book.suretyFor,Book.post,l,total_append,total]; rfl
  rw [delta,delta]
  have inc : (b.post e f).creditedBy .surety = b.creditedBy .surety + l.creditedBy .surety :=
    congrArg Compare.B.Totals.used (Compare.B.line_view b e f)
  rw [inc,prev.one]
  have named := row.named
  have diff := d.2.2.2.1
  cases he : e.fact <;> simp only [Posted,he] at tag <;>
    try (subst f; simp [l,Line.creditedBy]; done)
  case paid =>
    simp [he,Timeline.Named,Timeline.debtorRole] at named
    rcases named.2.2.1 with h|h <;> simp [h,diff,Ne.symm diff,Money] <;> omega
  case offsetApplied =>
    obtain ⟨_,_,rfl⟩ := tag
    simp [l,Line.creditedBy]

theorem fund_step (d : Timeline.Distinct t) (row : Timeline.GoodAt t b.events e)
    (view : visible (priorHistory t b e) = b.events)
    (prev : Funding t b) (ok : step t (qualify p) b e = .ok v) : Funding t v := by
  obtain ⟨_,f,cl,hf,rfl⟩ := step_ok ok
  refine ⟨by_target d row cl hf prev,?_⟩
  rw [events_post]
  have bound := Nat.le_trans prev.bound (limit_mono t b.events [e])
  have amount : (b.post e f).creditedBy .surety =
      (Compare.B.advance t (Compare.B.readZ b) e).used :=
    congrArg Compare.B.Totals.used (Compare.B.z_step d ok)
  rw [amount]
  cases he : e.fact <;>
    simp only [Compare.B.advance,Compare.B.effect,he,Compare.B.readZ] <;> try exact bound
  case paid x y w n =>
    by_cases ext : y = t.creditor
    · simp only [if_pos ext]
      by_cases payer : x = t.surety
      · rw [if_pos payer]
        have tag := posted cl hf
        simp only [Posted,he,if_pos ext,payer] at tag
        obtain ⟨s,pol,_,_,room⟩ := in_force tag.1 view
        have used := prev.bound
        simp only [limit,pol,contract_extend pol,Option.map,Option.getD,Money] at used ⊢
        simp only [Money] at room
        omega
      · rw [if_neg payer,Nat.add_zero];exact bound
    · rw [if_neg ext];exact bound

theorem visible_before (row : Timeline.GoodAt t b.events e)
    (own : ∀ z ∈ b.events, z.debt = t.debt) : visible (priorHistory t b e) = b.events := by
  have go (xs : List Event) (sub : ∀ z ∈ xs, z ∈ b.events) :
      visible ⟨t,e.day,xs⟩ = xs := by
    unfold visible
    simp only
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      have m := sub z (.head ..)
      have yes : (z.debt == t.debt && z.day ≤ e.day) = true :=
        by simp [own _ m,Timeline.before_le (row.ordered _ m)]
      rw [List.filter_cons,if_pos yes,ih (fun y h => sub _ (.tail _ h))]
  exact go _ (fun _ m => m)

theorem funding {all : List Event} (valid : Timeline.Valid t all)
    (cut : all = xs ++ ys) (ok : run t (qualify p) (.initial t) xs = .ok b) : Funding t b := by
  have go (rest : List Event) (u : Book) (order : all = u.events ++ (rest ++ ys))
      (prev : Funding t u) (past : run t (qualify p) u rest = .ok b) : Funding t b := by
    induction rest generalizing u with
    | nil => cases Except.ok.inj past;exact prev
    | cons e es ih =>
      rw [run] at past
      split at past
      · contradiction
      next v stepV =>
        have row := valid.atRow u.events e (es ++ ys) order
        have view := visible_before row (fun z m => valid.debt (by
          rw [order];exact List.mem_append_of_mem_left _ m))
        have inc := fund_step valid.distinct row view prev stepV
        have trace := (one_step valid.distinct stepV).trace
        exact ih v (by rw [trace,List.append_assoc];exact order) inc past
  exact go xs (.initial t) cut ⟨rfl,Nat.zero_le _⟩ ok

end Mixed.B
