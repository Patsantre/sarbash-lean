import Dogma.SecondaryOpposition
import Dogma.SecondaryAttendanceTests
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace Dogma.Secondary.Triangle.Opposition.Tests
open Triangle.Tests (full priorForty sure)
open Notice.Tests (prompt notified without warn joinAt litigated)
open Notice.Attendance.Tests (late later)

def charge (p : Payment) (n : Nat) : Request :=
  ⟨⟨71,17,⟨11,1⟩,title p n⟩,.yes⟩
def old : Objection := ⟨61,2,1,17,7,8,.yes⟩
def due (p : Payment) (n : Nat) (a := without) (m := old) :=
  ask .paid p a (charge p n) m

theorem own :
    due full 100=some .yes ∧ due full 1=some .yes ∧
    due full 0=none ∧ due full 101=none ∧
    due full 100 without {old with holder:=1}=none ∧
    due full 100 without {old with opponent:=3}=none ∧
    due full 100 without {old with deal:=18}=none ∧
    due full 100 without {old with debt:=9}=none ∧
    due full 100 without {old with previous:=3}=none ∧
    due full 100 without {old with heldThen:=.unknown}=some .unknown ∧
    due full 100 without {old with heldThen:=.no}=some .no ∧
    due full 100 without {old with heldThen:=.conflict}=some .conflict ∧
    due sure 100=none ∧ due priorForty 45=some .yes ∧
    due priorForty 46=none ∧ due priorForty 60=none := by
  repeat' first | apply And.intro | rfl

def change (e : Item Title) := ask .paid full without ⟨e,.yes⟩ old
def invoice := (charge full 100).bill

theorem identification :
    change invoice=some .yes ∧ change {invoice with uid:=8}=none ∧
    change {invoice with uid:=42}=none ∧ change {invoice with deal:=18}=none ∧
    change {invoice with time:=⟨9,4⟩}=none ∧ change {invoice with time:=⟨10,1⟩}=none ∧
    change {invoice with time:=⟨10,2⟩}=some .yes ∧
    change {invoice with what:={invoice.what with paid:=43}}=none ∧
    change {invoice with what:={invoice.what with creditor:=1}}=none ∧
    change {invoice with what:={invoice.what with debtor:=4}}=none ∧
    ask .paid full without {charge full 100 with first:=.unknown} old=none := by
  repeat' first | apply And.intro | rfl

theorem omissions :
    due full 100 notified=some .no ∧ due full 100 prompt=some .no ∧
    due full 100 {notified with letters:=[warn 6]}=some .yes ∧
    due full 100 {prompt with letters:=[]}=some .yes ∧
    due full 100 {prompt with joins:=[]}=some .yes ∧
    due full 100 {prompt with complete:=.unknown}=none ∧
    due full 100 (litigated 6)=some .yes ∧
    ask .review full (litigated 6) (charge full 100) old=some .no ∧
    due full 100 late=some .no ∧ ask .review full late (charge full 100) old=some .yes ∧
    ask .review full later (charge full 100) old=some .no := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.Triangle.Opposition.Tests
