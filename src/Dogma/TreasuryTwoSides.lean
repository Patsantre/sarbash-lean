import Dogma.TreasurySingle
import Dogma.TreasuryRecordTests

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
namespace Dogma.Edict.Treasury.Public.Tests
open Export (day via route goods)
open Record.Tests (a d p contested)

def seller := {a with cost:={a.cost with units:=3}}
def buyer := {a with claimant:=4,cost:={a.cost with victim:=4,id:=26,units:=7}}
def s := fromClaim seller
def b := fromClaim buyer
def book : Record.Index.Register := ⟨.yes,[s.row,b.row],[]⟩
def appeal := Path.decision .parties d p
def own := Path.decision .applicant d p
def other := {d with lifting:={d.lifting with result:=.repeal}}
def condition (v : Path) (w : Case) (n := 20) :=
  balance book w (day n) v true
def seeAt (es : List Record.Decision) (i t : Nat) :=
  view contested [63] es i (day t)

theorem onBoth :
    seeAt [] 3 6 = none ∧ seeAt [] 4 8 = some ⟨true,false⟩ ∧
    seeAt [] 3 10 = some ⟨true,true⟩ ∧ seeAt [] 4 10 = some ⟨true,true⟩ ∧
    seeAt [] 63 10 = some ⟨true,true⟩ ∧ seeAt [] 64 10 = none ∧
    seeAt [d] 63 14 = some ⟨true,true⟩ ∧ seeAt [d] 63 16 = some ⟨false,false⟩ ∧
    seeAt [other] 63 16 = some ⟨true,false⟩ ∧
    view {contested with binding:=false} [] [] 3 (day 10)=some ⟨true,true⟩ ∧
    reaches .inForce goods {contested with binding:=false} [route] (day 10)=false ∧
    mayFile contested (day 8) 3 .yes=.yes ∧ mayFile contested (day 8) 4 .yes=.yes ∧
    mayFile contested (day 8) 63 .yes=.no ∧
    mayFile contested (day 8) 4 .unknown=.unknown := by
  repeat' first | apply And.intro | rfl

theorem twoParties :
    Record.Index.linked book .judgment buyer d (some p) (day 20) .yes .yes =
      (true,some 0,none) ∧
    condition own s=some 3 ∧ condition own b=none ∧
    condition appeal s=some 3 ∧ condition appeal b=some 7 ∧
    condition (.decision .parties d {p with applicant:=81}) b=none ∧
    condition (.decision .parties d {p with court:=91}) b=none ∧
    condition (.decision .parties other p) b=none ∧
    condition appeal b 15=none ∧ condition appeal b 16=some 7 ∧
    condition appeal (fromClaim {buyer with allegesViolation:=false})=some 7 := by
  repeat' first | apply And.intro | rfl

theorem priorDay :
    claim .alsoRepeal buyer (day 14) true true=none ∧
    claim .judgment buyer (day 14) true true=none ∧
    condition .referral b 13=none ∧ condition .referral b 14=some 7 ∧
    condition appeal b 14=none ∧
    paths book b (day 14) .referral .yes=[(true,some 7)] ∧
    paths book b (day 14) .referral .no=[(false,none)] ∧
    paths book b (day 14) .referral .unknown=[(false,none),(true,some 7)] ∧
    paths book b (day 14) .referral .conflict=[] ∧
    condition .referral {b with ways:=[route,via]} 14=none ∧
    condition .referral {b with position:=8} 14=none ∧
    condition .referral {b with motives:=Export.motive true} 14=none := by
  repeat' first | apply And.intro | rfl

def later (c : Bool) := {b with loss:={b.loss with linked:=c,atTime:=day 17}}
def extra (c : Bool) (v : Path) :=
  balance ⟨.yes,[(later c).row],[]⟩ (later c) (day 19) v true

theorem lateCost :
    extra true appeal=some 7 ∧ extra false appeal=none ∧
    extra true .referral=some 7 ∧ extra false .referral=none ∧
    condition appeal (later true)=none ∧ condition .referral (later true)=none := by
  repeat' first | apply And.intro | rfl

def pay (id k who sender n t : Nat) : Item Delivery :=
  ⟨id,17,day t,⟨k,sender,who,.money 1,n⟩⟩
def cashBook := {book with money:=[pay 52 25 3 82 2 18,pay 53 26 4 82 5 19]}
def dueAt (w : Case) (v : Path) (r := cashBook) :=
  balance r w (day 20) v true

theorem bothExpenses :
    dueAt s own=some 1 ∧ dueAt b appeal=some 2 ∧ dueAt b .referral=some 2 ∧
    dueAt b appeal {book with money:=[pay 52 26 4 81 5 18]}=some 7 ∧
    dueAt b appeal {book with money:=[pay 52 26 3 82 5 18]}=some 7 ∧
    dueAt b appeal {book with money:=[pay 52 26 4 82 5 13]}=some 7 ∧
    dueAt b appeal {book with money:=[pay 52 25 3 82 2 18,pay 52 26 4 82 5 19]}=none ∧
    dueAt b appeal {cashBook with losses:=[s.row,b.row,b.row]}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Edict.Treasury.Public.Tests
