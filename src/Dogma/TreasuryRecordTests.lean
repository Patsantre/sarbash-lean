import Dogma.TreasuryRecord
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
namespace Dogma.Edict.Treasury.Record.Tests
open Treasury.Tests (prior receipt repealed)
open Export (day order)
def contested := {order with challenged:=true}
def a := {prior with caseFile:={prior.caseFile with events:={prior.caseFile.events with g:=contested}}}
def p : Petition := ⟨contested,3,92,day 8⟩
def d : Decision := ⟨contested,92,endOf a,day 16,.yes⟩
def stop : Decision := ⟨order,81,endOf repealed,day 16,.yes⟩
def test (v : Reading) (b : Claim) (r : Decision) (j : Option Petition)
    (u := Evidence.yes) (y := Evidence.yes) (k := 82) :=
  examine v b r j (day 20) u y [receipt k 2]
def unclear := ((true,some 2,none) : Bool × Option Nat × Option (List (Bool × Bool × Option Nat)))
def ok := (true,some 2,some [(true,true,some 4)])
theorem proof :
    test .judgment a d (some p)=ok ∧
    test .judgment a d (some p) .unknown .yes=(true,some 2,some [(false,true,none),(true,true,some 4)]) ∧
    test .judgment a d (some p) .yes .unknown=(true,some 2,some [(true,false,none),(true,true,some 4)]) ∧
    test .judgment a d (some p) .yes .yes 81=(true,some 0,some [(true,true,some 6)]) ∧
    test .judgment a d none=unclear ∧
    test .judgment a d (some {p with court:=81})=unclear ∧
    test .judgment a d (some {p with filed:=day 15})=unclear ∧
    test .judgment a d (some {p with applicant:=4})=unclear ∧
    test .judgment a d (some {p with act:={contested with target:={contested.target with deal:=99}}})=unclear ∧
    test .judgment a {d with act:={contested with territory:=7}} (some p)=unclear ∧
    test .judgment a {d with known:=day 21} (some p)=unclear ∧
    test .judgment a {d with confirmed:=.unknown} (some p)=unclear ∧
    test .judgment repealed stop none=(true,some 2,some [(true,true,none)]) ∧
    test .alsoRepeal repealed stop none=ok := by
  repeat' first | apply And.intro | rfl
end Dogma.Edict.Treasury.Record.Tests
