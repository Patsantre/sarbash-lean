import Dogma.ConditionalRelation
import Dogma.AmountBridge




set_option autoImplicit false
namespace Dogma.Conditions.Relation.Bridge
open Revision



def request (b : Bond) (t : Moment) : Integrated.Request :=
  let spare := b.creditor + b.debtor + 1
  let terms : Life.Terms := ⟨b.key,b.creditor,b.debtor,spare,spare+1,b.units,true⟩
  let i : Revision.Input :=
    ⟨⟨⟨terms,t.day,[⟨1,b.key,0,0,.opened⟩]⟩,some t.day,OutsideRole.rules⟩,{},{}⟩
  Integrated.Tests.recorded i

theorem same_position (b t) :
    let h := (request b t).input.story.raw
    h.terms.debt = b.key ∧ h.terms.creditor = b.creditor ∧ h.terms.original = b.debtor ∧
    h.terms.principal = b.units ∧ h.asOf = t.day ∧ h.events = [⟨1,b.key,0,0,.opened⟩] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem previous_amount (b t p z) (h : Integrated.evaluate (request b t) p = .ok z) :
    z.answer.principal.book.remaining = b.units := by
  have total := Amount.Bridge.aggregate _ _ _ h
  have pred : Amount.Bridge.predict (request b t).input = (0,0,b.units,0,0) := by
    change (let (c,o) := Compare.B.sums _ (Life.visible
       (principalInput (request b t).input.story).raw)
      (c,o,b.units-(c+o),min b.units (c+o),c+o-b.units)) = _
    simp [Life.visible, request, Integrated.Tests.recorded, Integrated.Request.input,
      principalInput, ProposalCheck.Request.input, Revision.separate, marks, OutsideRole.rules, List.filter,
      Compare.B.sums, Compare.B.effect]
  rw [pred] at total
  exact congrArg (fun u => u.2.2.1) total

def previous (x : Document) (t : Moment) : Except Integrated.Error (Nat × Nat) :=
  match Integrated.evaluate (request x.one t) Integrated.strict with
  | .error e => .error e
  | .ok f => (Integrated.evaluate (request x.two t) Integrated.strict).map
        fun s => (f.answer.principal.book.remaining,s.answer.principal.book.remaining)

theorem previous_iff (x t m n) :
    previous x t = .ok (m,n) ↔
    (∃ f, Integrated.Recorded (request x.one t) f ∧ f.passes Integrated.strict = true) ∧
    (∃ s, Integrated.Recorded (request x.two t) s ∧ s.passes Integrated.strict = true) ∧
    x.one.units = m ∧ x.two.units = n := by
  simp only [previous, ←Integrated.graph]
  cases h : Integrated.evaluate (request x.one t) Integrated.strict with
  | error e => simp [Except.map]
  | ok f =>
    cases k : Integrated.evaluate (request x.two t) Integrated.strict with
    | error e => simp [Except.map]
    | ok s => simp [Except.map, previous_amount _ _ _ _ h, previous_amount _ _ _ _ k]

def units (b : Option Bond) := (b.map Bond.units).getD 0

def current (v : Source) (x : Document) (a : Term) (w : Watch) :=
  (run v x a w).map (fun r => (units r.one, units r.two))



theorem difference_iff (v x a w r m n) (endings : a.changed = .endRight ∨ a.changed = .endDeal)
    (old : previous x w.now = .ok (m,n)) (new : run v x a w = some r) :
    0 < m ∧ 0 < n ∧
    (units r.one ≠ m ↔ ∃ z, Grounded a w z) ∧
    (units r.two ≠ n ↔ a.changed = .endDeal ∧ ∃ z, Grounded a w z) ∧
    (units r.two = n ↔ r.continues = true) := by
  obtain ⟨_,_,rfl,rfl⟩ := (previous_iff ..).mp old
  obtain ⟨ok,out⟩ := (run_iff ..).mp new
  have p := ((monetary_iff ..).mp ok.1.1.1).2.2.2.1
  have q := ((monetary_iff ..).mp ok.1.1.2.1).2.2.2.1
  refine ⟨p,q,?_⟩
  have left := Nat.ne_of_gt p
  have right := Nat.ne_of_gt q
  rcases out with ⟨no,init⟩ | ⟨z,g,out⟩
  · rcases endings with h | h <;> simp [Initial,h] at init <;> subst r <;>
      simp [units,Report.continues,no]
  · have existsFact : ∃ z, Grounded a w z := ⟨z,g⟩
    rcases endings with h | h <;> simp [Effect,h] at out <;> subst r <;>
      simp [units,Report.continues,existsFact,left.symm,right.symm,h]

end Dogma.Conditions.Relation.Bridge
