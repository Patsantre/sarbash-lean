import Dogma.AgencyTriplePaid
import Dogma.AgencyCostTests
set_option autoImplicit false
set_option maxHeartbeats 11800000
set_option maxRecDepth 18000
namespace Dogma.Redress.Replacement.Repair.Postings.Triple.Tests
open Release.Postings (Money)
open Actual (u)
open Rights.Tests (bill repair block)
open Agency.Ledger (Leg)
open Trial (lot file)
open Examples (f)
def through (b : Bond) (a : List Leg) (c:=Recipient.Capacity.none) : Money :=
  ⟨⟨b,[⟨67,b.creditor,b.key,b.deal,c⟩],[],false⟩,a⟩
def invoiceIn := Billing.Tests.wire 80 1 67
def invoiceOut (n:=145) (m:=80) : Item Delivery := ⟨n,8,u 2,⟨41,67,5,.money 1,m⟩⟩
def given (id:=18) (j:=145) (m:=80) :=
  let x := file (lot [] id)
  {x with expense:=some {repair with cost:={repair.cost with payments:=[invoiceIn,invoiceOut j m]}}}

def part := Shares.Part.mk 60 (block 0 60)
def creditIn := {Pay.Tests.a.paid with what:={Pay.Tests.a.paid.what with recipient:=67}}
def creditOut (n i a : Nat) : Item Delivery := ⟨n,4,u i,⟨104,67,3,.money 1,a⟩⟩
def actual (n i a : Nat) (k:=0) : Pay.Applied :=
  ⟨⟨n,4,u i,⟨60,2,3,.money 1,a⟩⟩,block k a⟩
def direct := [Pay.Tests.a]
def details (k:=146) := [actual k 5 40]
def journal (id:=18) (j:=145) (k:=146) (m:=80)
    (p:=Recipient.Capacity.none) (r:=Recipient.Capacity.none) : Books :=
  ⟨⟨f .none,lot [] id⟩,
   some (through (Billing.owed repair.cost.invoice) [⟨invoiceIn,[invoiceOut j m]⟩] p),
   [through (Pay.debt bill part) [⟨creditIn,[creditOut k 5 40]⟩] r],
   if r=.valid then direct else details k⟩
def ask (a:=journal) (x:=given) (i:=5) := review .specific .author x a (u i)
def stages (a:=journal) (x:=given) (i:=5) :=
  let t := u i
  (sameWork x a t,invoice x a t,confirmed .author x a t,independent x a t,
    issue .specific .author a.work.receiver a.work.paths (prepare .author x a t) a.details t)
def both (id:=18) (j:=145) (k:=146) (m:=80) (i:=5)
    (p:=Recipient.Capacity.none) (r:=Recipient.Capacity.none) :=
  ask (journal id j k m p r) (given id j m) i

def splitBook (offset:=16) (n:=24) :=
  let line := through (Pay.debt bill part) [⟨creditIn,[creditOut 146 5 16,creditOut 147 6 n]⟩]
  {journal with refunds:=[line],details:=[actual 146 5 16,actual 147 6 n offset]}

def changeCash (p : Item Delivery) :=
  {journal with refunds:=[through (Pay.debt bill part) [⟨p,[creditOut 146 5 40]⟩]]}
def transfer := [(true,Pay.Result.mk 80 40 40 40 0)]
def pending := [(true,Pay.Result.mk 80 0 0 80 0)]
theorem collisions :
    both=transfer ∧ both 41=[] ∧ both 104 141 145=[] ∧
    both 104 141 145 (i:=3)=pending ∧ both 104 141 145 (i:=4)=[] ∧
    both 18 145 145=[] ∧ both 18 145 145 80 5 .valid .valid=[] ∧
    both 18 21=[] ∧ both 18 145 20=[] ∧ both 18 104 145=[] ∧
    stages (journal 41) (given 41)=(true,true,true,false,none) ∧
    stages (journal 104 141 145) (given 104 141)=(true,true,true,false,none) := by
  repeat' first | apply And.intro | rfl

theorem directions :
    both (i:=4)=pending ∧ both (i:=4) (r:=.valid)=transfer ∧
    both (i:=5) (r:=.valid)=transfer ∧
    both (m:=65)=transfer ∧ both (m:=64)=[] ∧ both (m:=64) (p:=.valid)=transfer ∧
    both (m:=81)=[] ∧ ask {journal with details:=direct}=[] ∧
    ask {journal with details:=[]}=[] ∧ ask {journal with supplier:=none}=[] ∧
    ask (changeCash {creditIn with what:={creditIn.what with giver:=9}})=[] ∧
    ask (changeCash {creditIn with what:={creditIn.what with recipient:=9}})=[] ∧
    ask (changeCash {creditIn with what:={creditIn.what with object:=.money 2}})=[] ∧
    ask (changeCash {creditIn with time:=u 3})=[] ∧
    ask {journal with details:=[actual 147 5 40]}=[] := by
  repeat' first | apply And.intro | rfl

theorem splitPayments :
    ask splitBook given 4=pending ∧
    ask splitBook=[(true,⟨80,16,16,64,0⟩)] ∧
    ask splitBook given 6=transfer ∧
    ask (splitBook 0) given 6=[(true,⟨80,40,24,56,16⟩)] ∧
    ask (splitBook 16 25) given 6=[] ∧
    ask journal {given with liable:=.unknown}=[(false,⟨60,40,40,20,0⟩),(true,⟨80,40,40,40,0⟩)] ∧
    review .general .author {given with liable:=.unknown} journal (u 5)=transfer := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Replacement.Repair.Postings.Triple.Tests
