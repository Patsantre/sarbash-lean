import Dogma.DatedReturnTests
import Dogma.ReturnLedgerTests
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.Deposit.Returned.Application




structure Letter where
  posted : Key
  arrived : Key
  thisRequest : Bool

def fits (xs : Tape) (s : Sale) (l : Letter) :=
  l.thisRequest &&
  xs.any (fun a => a.uid==l.arrived && a.what.move==.request l.posted &&
    xs.any (fun b => b.uid==l.posted && b.what.move==.sent && b.time.earlier a.time &&
      s.refusal.any (fun r => r.time.earlier b.time))) &&
  xs.all (fun a => decide (a.what.move = .request l.posted → a.uid=l.arrived))

def Fits (xs : Tape) (s : Sale) (l : Letter) :=
  l.thisRequest=true ∧
  (∃ a ∈ xs, a.uid=l.arrived ∧ a.what.move=.request l.posted ∧
    ∃ b ∈ xs, b.uid=l.posted ∧ b.what.move=.sent ∧ b.time.earlier a.time=true ∧
    ∃ r, s.refusal=some r ∧ r.time.earlier b.time=true) ∧
  ∀ a ∈ xs, a.what.move=.request l.posted → a.uid=l.arrived

theorem fits_iff (xs s l) : fits xs s l=true ↔ Fits xs s l := by
  have impl (a b : Prop) : (¬a ∨ b) ↔ (a → b) :=
    ⟨fun j z => j.resolve_left (fun w => w z),fun h => (Classical.em a).elim (fun y => Or.inr (h y)) Or.inl⟩
  cases h : s.refusal <;>
    simp [fits,Fits,h,List.any_eq_true,List.all_eq_true,Option.any,and_assoc,impl]

def original (f d xs t s link l) :=
  linked f d xs t s link (some l.arrived) && fits (part xs t) s l
theorem proof (f d xs t s link l) :
    original f d xs t s link l=true ↔
      linked f d xs t s link (some l.arrived)=true ∧ Fits (part xs t) s l := by
  rw [original,Bool.and_eq_true,fits_iff]

theorem noCopy (f d xs t s link l)
    (ok : original f d xs t s link l=true)
    (a b : Step) (i : a ∈ part xs t) (j : b ∈ part xs t)
    (a' : a.what.move=.request l.posted) (b' : b.what.move=.request l.posted) :
    a.uid=b.uid := by
  have h := ((proof ..).mp ok).2.2.2
  exact (h a i a').trans (h b j b').symm

open Trials
open Returned.Tests
def arrives := act realty 15 8 4 (.request 4)
def twice := [sent realty,demandAt realty,arrives,disburse realty .buyer 5]
def refile := [act realty 4 7 6 .sent,demandAt realty,arrives,disburse realty .buyer 5]
def fresh := [act realty 4 7 6 .sent,demandAt realty,disburse realty .buyer]
def ask (xs : Tape) (s : Sale) (arrival : Key) (cause := true) :=
  original realty (tender realty) xs (endDay 8) s ⟨30,8,true⟩ ⟨4,arrival,cause⟩
theorem distinction :
    linked realty (tender realty) twice (endDay 8) (dropAt 8 2) ⟨30,8,true⟩ (some 15)=true ∧
    ask twice (dropAt 8 2) 15=false ∧
    ask refile (dropAt 7 4) 15=false ∧ ask refile (dropAt 7 4) 5=false ∧
    linked realty (tender realty) refile (endDay 8) (dropAt 7 4) ⟨30,8,true⟩ (some 5)=true ∧
    ask refunded (dropAt 7 4) 5=false ∧
    ask fresh (dropAt 7 4) 5=true ∧ ask fresh (dropAt 7 4) 5 false=false ∧
    ask fresh (dropAt 7 4) 15=false := by
  repeat' first | apply And.intro | rfl

open Ledger
open Ledger.Tests
def reply (notice : Forgiveness.File) (t : Moment) :=
  report {trial 85 with letter:=notice,paid:=[cash 28,{cash 37 with uid:=71,time:=⟨9,3⟩}]} t
theorem finalEarly :
    reply Ledger.Tests.before ⟨10,1⟩=none ∧
    reply {Ledger.Tests.before with mailed:=[sentBack 1]} ⟨10,1⟩=some (.objected,⟨0,65,35,0⟩) ∧
    reply {Ledger.Tests.before with message:={Ledger.Tests.before.message with what:={Ledger.Tests.before.message.what with harmsRights:=true}}}
      ⟨9,4⟩=some (.rightsHarmed,⟨0,65,35,0⟩) ∧
    reply {Ledger.Tests.before with mailed:=[sentBack 3]} ⟨10,3⟩=some (.discharged ⟨9,2⟩,⟨72,28,0,37⟩) := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Returned.Application
