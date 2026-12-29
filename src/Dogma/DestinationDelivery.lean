import Dogma.CarriageTrials


set_option autoImplicit false
namespace Dogma.Venue.DeliveryTo
open Carriage

structure Covenant where
  debt : Bond
  receiver : Person
  undertakenBy : Person
  pays : Person
  charge : Nat
  deriving Repr, DecidableEq

def attached (t : Terms) (a : Covenant) :=
  a.debt==t.claim && t.claim.basis==.agreement &&
    t.claim.creditor != t.claim.debtor && a.receiver==t.claim.creditor &&
    a.undertakenBy==t.claim.debtor && a.pays==t.claim.debtor

def caseOf (t : Terms) : Case :=
  ⟨t.claim,t.born,t.debtorHome,t.creditorHome,t.pointers,.goods (.deliver t.creditorHome.address)⟩
def shipment (t : Terms) (a : Covenant) : Costs.Freight :=
  ⟨t.creditorHome.address,none,t.creditorHome.address,[t.creditorHome.address],a.charge⟩
def destination (t : Terms) (a : Covenant) :=
  let point := t.creditorHome.address
  if attached t a && decide (point∈answers .explanation .all false (caseOf t))
    then some (point,a.pays,a.charge) else none

theorem recipient (t a n p k) : destination t a=some (n,p,k) ↔
    a.debt=t.claim ∧ t.claim.basis=.agreement ∧ t.claim.creditor≠t.claim.debtor ∧
    a.receiver=t.claim.creditor ∧ a.undertakenBy=t.claim.debtor ∧ a.pays=t.claim.debtor ∧
    Legal .explanation .all false (caseOf t) t.creditorHome.address ∧
    t.creditorHome.address=n ∧ a.pays=p ∧ a.charge=k := by
  have selected : destination t a=some (n,p,k) ↔
      (attached t a && decide (t.creditorHome.address∈answers .explanation .all false (caseOf t)))=true ∧
      (t.creditorHome.address,a.pays,a.charge)=(n,p,k) := by
    unfold destination
    dsimp only
    split <;> simp_all
  rw [selected]
  simp only [attached,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    answers_iff,Prod.mk.injEq,and_assoc]

theorem transport (t a n p k) (h : destination t a=some (n,p,k)) :
    n=t.creditorHome.address ∧ p=t.claim.debtor ∧
    (p,k)∈priceOfTrip .explanation (caseOf t) (shipment t a) [⟨.contract,a.pays⟩] := by
  obtain ⟨_,_,_,_,_,q,m,rfl,rfl,rfl⟩ := (recipient ..).mp h
  exact ⟨rfl,q,(trip_iff ..).mpr ⟨m,List.mem_cons_self ..,rfl,
    Or.inr ⟨_,List.mem_cons_self ..,rfl⟩⟩⟩

def arrival (t : Terms) (a : Covenant) (e : Quality.Event) :=
  (destination t a).any (fun z => e.place==z.1 && t.born.through e.act.time &&
    t.claim.direct e.act && e.act.what.units==t.claim.units)

theorem arrived (t a e) : arrival t a e=true ↔
    (∃ p k,destination t a=some (e.place,p,k)) ∧ t.born.through e.act.time=true ∧
    Qualifies t.claim e.act ∧ e.act.what.units=t.claim.units := by
  cases h : destination t a with
  | none => simp [arrival,h,Option.any]
  | some nk =>
    rcases nk with ⟨n,p,k⟩
    simp [arrival,h,Option.any,direct_iff,and_assoc]
    exact fun _ _ _ => eq_comm


def loaded (price freight premium : Nat) := price+freight+premium

theorem difference (price freight premium) :
    loaded price freight premium-price=freight+premium ∧
    (price+freight<loaded price freight premium ↔ 0<premium) := by
  unfold loaded
  omega

def covenant : Covenant := ⟨terms.claim,20,10,10,12⟩
def loadAt (n : Nat) : Quality.Event := ⟨⟨8,17,⟨6,2⟩,⟨7,10,20,.thing 7,100⟩⟩,n,false⟩

theorem compared :
    destination terms covenant=some (21,10,12) ∧
    arrival terms covenant (loadAt 21)=true ∧
    arrival terms covenant (loadAt 7)=false ∧ arrival terms covenant (loadAt 32)=false ∧
    destination {terms with creditorHome:=.individual 7} covenant=some (7,10,12) ∧
    destination terms {covenant with receiver:=30}=none ∧
    destination terms {covenant with debt:={terms.claim with source:=8}}=none ∧
    destination terms {covenant with pays:=20}=none ∧
    destination {terms with pointers:={otherTransaction:=some 8}} covenant=none ∧
    locate .explanation .all terms true route=[32] ∧
    loaded 100 12 3=115 ∧ loaded 100 12 0=112 := by decide
end Dogma.Venue.DeliveryTo
