import Dogma.GuaranteeException



set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.Inside
open Guarantee.Ledger (Payment)
structure Extra where
  paid : Item Payment
  becauseOf : Key
  event : Moment
  responsible : Person
  amount : Nat
  own : Evidence

def additional (x : File) (y : Extra) :=
  let g := text x
  let e := y.paid
  y.becauseOf==x.request.main.demand && y.responsible==g.parties.guarantor && y.own==.yes &&
  y.amount==e.what.units && decide (0<y.amount) && ((Review.arrived x.request).any fun t =>
    (Review.point t).earlier y.event && y.event.earlier e.time &&
    e.uid != x.paid.uid && e.uid != x.request.main.demand &&
    x.paid.time.earlier e.time && Ledger.applyTo g y.becauseOf x.cut e)

def together (x : File) (y : Extra) (v : Approach) (s : ExceptionScope) := do
  let (_,_,n) ← report x v
  if additional x y then
    some (n,part (text x) y.paid .sanction x.cut s x.grants)
  else none

theorem actualExtra (x y) : additional x y=true ↔
    y.becauseOf=x.request.main.demand ∧ y.responsible=(text x).parties.guarantor ∧ y.own=.yes ∧
    y.amount=y.paid.what.units ∧ 0<y.amount ∧
    ∃ t, Review.arrived x.request=some t ∧ (Review.point t).earlier y.event=true ∧
      y.event.earlier y.paid.time=true ∧ y.paid.uid≠x.paid.uid ∧
      y.paid.uid≠x.request.main.demand ∧ x.paid.time.earlier y.paid.time=true ∧
      Ledger.applyTo (text x) y.becauseOf x.cut y.paid=true := by
  cases w : Review.arrived x.request <;> simp [additional,w,Option.any,and_assoc]

theorem both (x y v s p n) : together x y v s=some (p,n) ↔
    (∃ a b,report x v=some (a,b,p)) ∧ additional x y=true ∧
      part (text x) y.paid .sanction x.cut s x.grants=n := by
  cases k : report x v with
  | none => simp [together,k]
  | some t =>
    obtain ⟨a,b,m⟩ := t
    simp [together,k,and_assoc,and_left_comm,and_comm]

theorem overall {x y v s p n} (h : together x y v s=some (p,n)) :
    x.paid.uid≠y.paid.uid ∧ p≤x.paid.what.units ∧ n≤y.paid.what.units ∧
    p+n≤x.paid.what.units+y.paid.what.units := by
  obtain ⟨⟨_,_,m⟩,ok,rfl⟩ := (both ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,w,_⟩ := (actualExtra ..).mp ok
  exact ⟨Ne.symm w,(bound m).1,atMost ..,Nat.add_le_add (bound m).1 (atMost ..)⟩

theorem restriction {x y v s p n} (h : together x y v s=some (p,n)) (m : Nat) (w : 0<m) :
    m≤n ↔ m≤y.paid.what.units ∧
      ((∃ a ∈ x.grants,Covers (text x) y.paid .sanction x.cut .agreement m a) ∨
       (s=.common ∧ ∃ a ∈ x.grants,Covers (text x) y.paid .sanction x.cut .approval m a)) := by
  obtain ⟨_,_,rfl⟩ := (both ..).mp h
  simpa using part_iff (text x) y.paid .sanction x.cut s x.grants m w
end Dogma.Guarantee.Recourse.Inside
