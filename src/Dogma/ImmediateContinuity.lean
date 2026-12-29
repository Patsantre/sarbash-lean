import Dogma.ImmediateMoment
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated

def stayed (b e : Packet) (v : Trigger) (m : Message) :=
  if recorded e.asOf m then
    match act e.asOf m v with
    | none => true
    | some a => if a.prompt=.yes then
        recorded b.asOf m && act b.asOf m v==some a else true
  else true

theorem stayed_iff (b e v m) :
    stayed b e v m=true ↔ (recorded e.asOf m=true → ∀ a, act e.asOf m v=some a →
       a.prompt=.yes → recorded b.asOf m=true ∧ act b.asOf m v=some a) := by
  cases h : recorded e.asOf m <;> cases k : act e.asOf m v <;> simp [stayed,h,k]
  rename_i a
  by_cases q : a.prompt=.yes <;> simp [q]

def consistent (b e : Packet) (v : Trigger) :=
  b.asOf.through e.asOf && b.mail==e.mail &&
  if (b.scope v).expired=.yes then
    (e.scope v).expired== .yes &&
      if (b.scope v).exhaustive=.yes then e.mail.all (stayed b e v) else true
  else true

theorem consistent_iff (b e v) :
    consistent b e v=true ↔ SameRecord b e v := by
  by_cases d : (b.scope v).expired=.yes <;> by_cases j : (b.scope v).exhaustive=.yes <;>
    simp [consistent,SameRecord,d,j,and_assoc,List.all_eq_true,stayed_iff]

theorem comparable (i n b e x y v)
    (first : docket i n b=.ok x) (last : docket i n e=.ok y)
    (both : consistent b e v=true) :
    (match v with | .dispatch => x.sent | .delivery => x.received)=.missed →
    (match v with | .dispatch => y.sent | .delivery => y.received)≠.performed := by
  obtain ⟨_,_,_,_,p,q⟩ := attaches _ _ _ _ first
  obtain ⟨_,_,_,_,p',q'⟩ := attaches _ _ _ _ last
  have h := cannotTurn b e v ((consistent_iff ..).mp both)
  cases v <;> simp only [p,q,p',q'] <;> exact h

end Dogma.Repeat.Immediate
