import Dogma.CessionReceipts
import Dogma.CessionExpense
import Dogma.CessionConsent
set_option autoImplicit false
namespace Dogma.Cession.Bank




structure Placement where
  r : Right
  m : Move
  bargain : Bargain
  facts : Votes.Facts
  unit : Key
  citizen : Bool
  former : Key
  current : Key
  deriving DecidableEq, Repr

def allowed (x : Placement) := Votes.features x.r x.m x.bargain.quantity x.facts

def stage (x : Placement) : Event := ⟨x.m,.agreement x.bargain,some x.m.date⟩
def source (x : Placement) : Cost.Facts :=
  ⟨x.r,stage x,allowed x,x.facts.approvals,x.citizen,x.unit,false,false⟩

def cash (x : Placement) :=
  x.r.b.object==.money x.unit && x.r.b.conduct==.doAct && x.former != x.current

def place (x : Placement) (t : Moment) : Option Share :=
  if cash x then change x.r (stage x) t (allowed x) else none

theorem place_iff (x t s) : place x t=some s ↔
    x.r.b.object=.money x.unit ∧ x.r.b.conduct=.doAct ∧ x.former≠x.current ∧
    Votes.Permitted x.r x.m x.bargain.quantity x.facts ∧
    Change x.r (stage x) t (allowed x) s := by
  have h (a : Change x.r (stage x) t (allowed x) s) : allowed x=true := a.2.2.2.2.2.2.2.1
  rw [← Votes.features_iff]
  change _ ↔ _ ∧ _ ∧ _ ∧ allowed x=true ∧ _
  have k : (allowed x=true ∧ Change x.r (stage x) t (allowed x) s) ↔
      Change x.r (stage x) t (allowed x) s := ⟨And.right,fun p => ⟨h p,p⟩⟩
  rw [k,←change_iff]
  simp [place,cash,and_assoc]
  split <;> simp_all

theorem parts (x t s) (h : place x t=some s) :
    s.prior.b.units+s.acquired.b.units=x.r.b.units ∧ s.acquired.b.units=x.bargain.quantity ∧
    s.acquired.b.creditor=x.m.next ∧ s.acquired.b.debtor=x.m.debtor ∧
    s.acquired.b.object=.money x.unit ∧ s.prior.b.creditor=x.m.old := by
  obtain ⟨a,_,_,p,y⟩ := (place_iff ..).mp h
  have w := p.2.2.2.2.1
  obtain ⟨_,_,⟨_,_,d,b,_⟩,_,_,_,_,_,z⟩ := y
  have cap : min x.r.b.units x.bargain.quantity=x.bargain.quantity := by omega
  rw [←split_iff] at z
  simp only [stage,count,cap] at z
  subst s
  simp [splitAt,d,b,a,stage]; omega

structure Instruction where
  id : Key
  reference : Move
  payer : Person
  number : Key
  amount : Nat
  ordered : Moment
  deriving DecidableEq, Repr

structure Posting where
  id : Key
  order : Key
  reference : Move
  fromParty : Person
  unit : Key
  number : Key
  amount : Nat
  booked : Moment
  received : Bool
  deriving DecidableEq, Repr

def owner (x : Placement) (k : Key) :=
  if k=x.former then some x.m.old else if k=x.current then some x.m.next else none

theorem account (x k p) (d : x.former≠x.current) : owner x k=some p ↔
    (k=x.former ∧ p=x.m.old) ∨ (k=x.current ∧ p=x.m.next) := by
  by_cases h : k=x.former
  · simp [owner,h,d,eq_comm]
  by_cases y : k=x.current <;> simp [owner,h,y,eq_comm] <;> simp_all

def addressed (x : Placement) (i : Instruction) (t : Moment) :=
  i.reference == x.m && i.payer==x.m.debtor && i.id != x.m.id &&
    x.m.date.earlier i.ordered && i.ordered.through t &&
    decide (0<i.amount ∧ i.amount≤x.bargain.quantity)

def posted (x : Placement) (i : Instruction) (p : Posting) (t : Moment) :=
  addressed x i t && p.id != i.id && p.id != x.m.id && p.order==i.id &&
  p.reference==x.m && p.fromParty==x.m.debtor && p.unit==x.unit &&
  p.amount==i.amount && i.ordered.through p.booked && p.booked.through t && p.received

theorem booked_iff (x i p t) : posted x i p t=true ↔
    i.reference=x.m ∧ i.payer=x.m.debtor ∧ i.id≠x.m.id ∧
    x.m.date.earlier i.ordered=true ∧ i.ordered.through t=true ∧ 0<i.amount ∧ i.amount≤x.bargain.quantity ∧
    p.id≠i.id ∧ p.id≠x.m.id ∧ p.order=i.id ∧ p.reference=x.m ∧ p.fromParty=x.m.debtor ∧
    p.unit=x.unit ∧ p.amount=i.amount ∧ i.ordered.through p.booked=true ∧
    p.booked.through t=true ∧ p.received=true := by simp [posted,addressed,and_assoc]

def credit (x : Placement) (i : Instruction) (p : Posting) (t : Moment) : Option (Item Delivery) := do
  if !(posted x i p t) then none else
    let who ← owner x p.number
    some ⟨p.id,x.m.deal,p.booked,⟨x.m.key,p.fromParty,who,.money p.unit,p.amount⟩⟩

theorem credited_iff (x i p t e) : credit x i p t=some e ↔
    posted x i p t=true ∧ ∃ a, owner x p.number=some a ∧
    e=⟨p.id,x.m.deal,p.booked,⟨x.m.key,p.fromParty,a,.money p.unit,p.amount⟩⟩ := by
  cases h : posted x i p t <;> cases k : owner x p.number <;> simp [credit,h,k] <;> exact eq_comm

theorem instructionAlone (x i p t k) :
    credit x {i with number:=k} p t=credit x i p t := rfl

end Dogma.Cession.Bank
