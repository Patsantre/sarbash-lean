import Dogma.Commissioned


set_option autoImplicit false
namespace Dogma.Foreign.Commission.Supply
open Actor

structure File where
  main : Bond
  inside : Bond
  sale : Moment
  purchase : Moment
  advance : Item Delivery
  onward : Item Delivery
  margin : Nat
  order : Item Order
  shipment : Item Delivery
  currency : Key
  deriving Repr, DecidableEq

def reverse (b : Bond) (k : Key) (x : Item Delivery) :=
  x.deal==b.deal && x.what.giver==b.creditor && x.what.recipient==b.debtor &&
    x.what.forKey==b.key && x.what.object==.money k && decide (0<x.what.units)
def frame (s : File) : Frame := {principal:=s.main,proposal:=s.shipment,directions:=[s.order]}
def goods : Object → Bool | .thing _ => true | _ => false
def sequence (s : File) :=
  s.sale.earlier s.purchase && s.purchase.earlier s.advance.time &&
    s.advance.time.earlier s.onward.time && s.onward.time.earlier s.order.time &&
    s.order.time.earlier s.shipment.time &&
    EventKeys.distinct [s.advance.uid,s.onward.uid,s.order.uid,s.shipment.uid]
def matchesStory (s : File) :=
  sequence s && goods s.main.object && s.order.what.termsRequire &&
    reverse s.main s.currency s.advance && reverse s.inside s.currency s.onward &&
    decide (0<s.margin) && s.onward.what.units+s.margin==s.advance.what.units

def showCase (s : File) (received : Bool) :=
  if matchesStory s then route (frame s) s.inside received else none

theorem profit (s received z) (h : showCase s received=some z) :
    s.main.creditor=s.advance.what.giver ∧ s.main.debtor=s.advance.what.recipient ∧
    s.inside.debtor=s.onward.what.recipient ∧ s.inside.creditor=s.onward.what.giver ∧
    s.advance.what.units=s.onward.what.units+s.margin ∧ 0<s.margin ∧
    z.against=s.main.debtor ∧ z.against≠s.shipment.what.giver ∧ z.required=true ∧
    z.remains+(if received then s.shipment.what.units else 0)=s.main.units ∧
    z.internalLeft+(if received then s.shipment.what.units else 0)=s.inside.units := by
  unfold showCase at h
  split at h
  · next g =>
    simp only [matchesStory,reverse,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at g
    obtain ⟨_,_,_,_,a,b,_,_,_,_,c,d,_,_,_,j,k⟩ := g
    exact ⟨a.symm,b.symm,d.symm,c.symm,k.symm,j,(obligations _ _ _ _ _ h).2⟩
  · contradiction

def sale : File :=
  ⟨factory.principal,supplier,⟨1,0⟩,⟨2,0⟩,
    ⟨11,17,⟨3,1⟩,⟨7,20,10,.money 1,120⟩⟩,⟨12,18,⟨4,1⟩,⟨9,10,30,.money 1,100⟩⟩,
    20,instruction true false,factory.proposal,1⟩

theorem changes :
    showCase sale false=some ⟨10,true,100,100⟩ ∧
    showCase sale true=some ⟨10,true,0,0⟩ ∧
    showCase {sale with margin:=19} true=none ∧
    showCase {sale with purchase:=sale.sale} true=none ∧
    showCase {sale with advance:={sale.advance with time:=⟨4,1⟩}} true=none ∧
    showCase {sale with onward:={sale.onward with uid:=6}} true=none ∧
    showCase {sale with onward:={sale.onward with what:={sale.onward.what with recipient:=31}}} true=none ∧
    showCase {sale with order:=instruction false true} true=none ∧
    showCase {sale with shipment:={sale.shipment with what:={sale.shipment.what with giver:=10}}} true=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.Commission.Supply
