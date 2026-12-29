import Dogma.OffsetSameObject


set_option autoImplicit false
namespace Dogma.Offset.Register

def two (s : Ledger) (a b : Key) (n : Nat) :=
  apply (apply s (.paid a n)) (.paid b n)

theorem sameResidue (s : Ledger) (i a b n : Nat) (diff : a ≠ b) :
    ∀ u, used (apply s (.net i a b n)) u = used (two s a b n) u := by
  intro u
  by_cases left : u = a
  · subst u
    simp [apply,two,used,diff]
    omega
  by_cases right : u = b
  · subst u
    simp [apply,two,used,Ne.symm diff]
    omega
  simp [apply,two,used,left,right]

def Comparison (s : Ledger) (i a b n : Nat) :=
  let z := apply s (.net i a b n)
  let q := two s a b n
  a≠b ∧ 0<n ∧ (∀ c, room z c = room q c) ∧
  z.money = s.money ∧ z.money a < q.money a ∧ z.money b < q.money b ∧
  z.seen i = true ∧ q.seen i = false ∧
  used (apply s (.paid a n)) b < used z b ∧
  used z a = used s a+n ∧ used z b = used s b+n

theorem compareStep (r p s e i a b n) (ok : step r p s e=some (.net i a b n)) :
    Comparison s i a b n := by
  obtain ⟨pos,diff,free,marked,_,_⟩ := balanced ok
  refine ⟨diff,pos,fun c => ?_,rfl,?_,?_,marked,free,?_,?_,?_⟩
  · unfold room
    rw [sameResidue _ _ _ _ _ diff]
  all_goals simp [apply,two,used,diff,Ne.symm diff] <;> omega

namespace Audit.Dates.Roles
theorem inHistory (g m r p v w es d rows) (ok : review g m r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : l.action=.net i a b n) :
    let u := Ban.registry (register g r) v w x
    ∃ e s, Reached m u (runPolicy p) {} (through es d) z.lines e l s ∧
      Lawful u s ∧ Lawful u (two s a b n) ∧ Comparison s i a b n := by
  obtain ⟨e,s,k,who,c,f,atRow,prior,after,_⟩ :=
    trace _ _ _ _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ mem inside net
  have q := (belongs _ _ _ _ _ _ _ _ _ atRow).2.2.2
  have aStep := (step_iff ..).mpr ((okRow ..).mp ((row_iff ..).mp q).2.1)
  rw [net] at aStep after
  have cmp := compareStep _ _ _ _ _ _ _ _ aStep
  refine ⟨e,s,atRow,prior,?_,cmp⟩
  intro j v h
  have z := after j v h
  change used (two s a b n) j ≤ v.b.units
  rw [← sameResidue _ i _ _ _ cmp.1]
  exact z

theorem trial :
    let s : Ledger := {money:=fun k => if k=10 then 3 else 0}
    let z := apply s (.net 32 10 20 8)
    let q := two s 10 20 8
    used z 10=11 ∧ used z 20=8 ∧ used z 30=0 ∧
    15-used z 10=4 ∧ 8-used z 20=0 ∧
    used q 10=11 ∧ used q 20=8 ∧
    z.money 10=3 ∧ q.money 10=11 ∧ z.money 20=0 ∧ q.money 20=8 ∧
    used (apply s (.paid 10 8)) 20=0 ∧ z.seen 32=true ∧ q.seen 32=false := by decide
end Audit.Dates.Roles
end Dogma.Offset.Register
