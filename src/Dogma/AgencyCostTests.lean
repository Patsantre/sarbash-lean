import Dogma.AgencyPaid
import Dogma.AgencyLawsuitTests
import Dogma.RepairPayTests
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 4200
namespace Dogma.Redress.Replacement.Repair.Postings.Trial
open Examples (a b f)
open Rights.Tests (bill self)
open Agency.Ledger
open Actual (u)
def lot (ys : List Pay) (n:=18) (w:=2) : List Leg := [⟨{a w with uid:=n},ys⟩]
def file (xs : List Leg) (x:=bill) :=
  {x with order:={x.order with c:={x.order.c with history:=rows xs}}}
def due (xs : List Leg) (x:=bill) (p:=Recipient.Capacity.none) :=
  amounts .specific .author (f p) xs (file xs x)
def why (xs : List Leg) (x:=bill) (p:=Recipient.Capacity.none) :=
  gate .author (f p) xs (file xs x)
def actual (xs : List Leg) (ys:=Pay.Tests.all) (j:=4) (x:=bill) :=
  settle .specific .author (f .none) xs (file xs x) ys (u j)
def reason (xs : List Leg) (ys:=Pay.Tests.all) (j:=4) (x:=bill) :=
  issue .specific .author (f .none) xs (file xs x) ys (u j)
def late := lot [b ⟨6,3⟩]
def later := lot [b (u 5)]
def start := lot [b]

theorem beforeDecision :
    decision .author (f .none) start (file start)=some false ∧
    why start=some .refused ∧ due start=[] ∧ due start self=[] ∧
    why (lot [b ⟨6,2⟩])=some .refused ∧
    why (lot [b] 18 44)=some .refused ∧ why (lot [] 18 3)=some .register ∧
    why (lot []) bill .valid=some .refused ∧
    due (lot []) bill .forged=[(true,80)] ∧ due (lot []) self=[(true,60)] := by
  repeat' first | apply And.intro | rfl

theorem afterDecision :
    decision .author (f .none) late (file late)=some true ∧
    why late=some .reassess ∧ due late=[] ∧ due late self=[] ∧
    why (lot [b (u 3)])=some .reassess ∧
    due later=[(true,80)] ∧ actual later=[(true,⟨80,40,40,40,0⟩)] ∧
    reason later (j:=5)=some .reassess ∧ actual later (j:=5)=[] ∧
    actual (lot []) (j:=6)=[(true,⟨80,95,80,0,15⟩)] := by
  repeat' first | apply And.intro | rfl

theorem seenKeys :
    why (lot [] 20)=some .duplicate ∧ why (lot [] 21)=some .duplicate ∧
    why (lot [] 22)=some .duplicate ∧ why (lot [] 41)=some .duplicate ∧
    due (lot [] 41)=[] ∧ due (lot [] 104)=[(true,80)] ∧
    reason (lot [] 104)=some .duplicate ∧ actual (lot [] 104)=[] ∧
    reason (lot [] 105)=none ∧ reason (lot [] 105) (j:=5)=some .duplicate := by
  repeat' first | apply And.intro | rfl

theorem choices :
    due (lot []) {bill with liable:=.unknown}=[(false,60),(true,80)] ∧
    why (lot []) {bill with expense:=some {Rights.Tests.repair with pieces:=[]}}=some .papers ∧
    reason (lot []) (j:=2)=some .earlier ∧
    reason (lot []) [Pay.Tests.a,Pay.Tests.a]=some .incompatible := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Replacement.Repair.Postings.Trial
