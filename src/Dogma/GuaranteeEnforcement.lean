import Dogma.GuaranteeDelay
set_option autoImplicit false
namespace Dogma.Guarantee.Ceiling.Delay
open Review (Clock Span Dates)
structure Demand where
  submitted : Moment
  instrument : Key
  original : Key
  creditor : Person
  respondent : Person
  subject : Asset
  amount : Nat
  deriving DecidableEq
structure Judgment where
  suit : Demand
  enforceable : Moment
  inForce : Evidence
  awarded : Nat

def protect (x : Case) (v : Span) (t : Moment) := do
  let (_,_,some n,a,.delay) ← report x t v .common | none
  if a<n then
    let g := x.d.text
    some (Demand.mk t g.id x.request.main.demand g.parties.named g.parties.guarantor g.object (n-a))
  else none

def enforce (x : Case) (v : Span) (t : Moment) (q : Judgment) := do
  let k ← protect x v q.suit.submitted
  let p ← protect x v t
  if k=q.suit ∧ q.suit.submitted.earlier q.enforceable=true ∧ q.enforceable.through t=true ∧
    q.inForce=Evidence.yes ∧ 0<q.awarded ∧ q.awarded=q.suit.amount
  then some (p.amount,min p.amount q.awarded)
  else none

theorem protected_iff (x v t p) : protect x v t=some p ↔
    ∃ w b n a, report x t v .common=some (w,b,some n,a,.delay) ∧ a<n ∧
    Demand.mk t x.d.text.id x.request.main.demand x.d.text.parties.named
      x.d.text.parties.guarantor x.d.text.object (n-a)=p := by
  cases h : report x t v .common with
  | none => simp [protect,h]
  | some r =>
    obtain ⟨w,b,l,a,s⟩ := r
    cases l <;> cases s <;> simp [protect,h,and_assoc]
theorem balance (x v t p) (h : protect x v t=some p) :
    0<p.amount ∧ p.amount≤x.face ∧
      ∃ a, a=Review.Parcel.credited (record x) t x.paid ∧ p.amount+a=x.request.requested := by
  obtain ⟨w,b,n,a,k,i,rfl⟩ := (protected_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,j,y,_⟩ := (claimed ..).mp k
  obtain ⟨u,_,d⟩ := limitOnDebt _ _ _ _ _ _ _ _ _ k
  exact ⟨by simp;omega,by simp;omega,a,y.symm,d.trans j.symm⟩

theorem execution (x v t q n b) : enforce x v t q=some (n,b) ↔
    protect x v q.suit.submitted=some q.suit ∧ q.suit.submitted.earlier q.enforceable=true ∧
    q.enforceable.through t=true ∧ q.inForce=.yes ∧ 0<q.awarded ∧ q.awarded=q.suit.amount ∧
    ∃ p, protect x v t=some p ∧ p.amount=n ∧ min p.amount q.awarded=b := by
  cases a : protect x v q.suit.submitted <;> cases d : protect x v t <;>
    simp [enforce,a,d,and_assoc]
theorem noSecond (x v t q n b) (h : enforce x v t q=some (n,b)) :
    b≤n ∧ b≤q.awarded ∧ n≤x.face := by
  obtain ⟨_,_,_,_,_,_,p,k,rfl,rfl⟩ := (execution ..).mp h
  exact ⟨Nat.min_le_left ..,Nat.min_le_right ..,(balance _ _ _ _ k).2.1⟩
end Dogma.Guarantee.Ceiling.Delay
