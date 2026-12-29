import Dogma.SecondaryPaperIndex
import Dogma.SecondaryBatchDates
set_option autoImplicit false
set_option maxHeartbeats 9500000
namespace Dogma.Secondary.Triangle.Batch.PaperIndex.Tests
open Triangle.Tests (priorForty)
open Notice.Tests (without)
open Batch.Tests (lot informed packet)
open Answer.Tests (response)

def draft (i : Key) (t : Moment) : Sheet := ⟨i,17,t,⟨1,2,9,7,2,none⟩⟩
def bill (xs : Stack) :=
  (review .paid priorForty without lot (response priorForty 45) xs).map (fun q => q.2.net)
def price (xs : Stack) := (estimate (planAt priorForty informed) lot packet xs).map Figures.adjusted
def paid (xs : Stack) := (verify priorForty informed lot packet xs).map (fun q => q.2.used)
def raw (i : Key) (t : Moment) :=
  let p := pay priorForty ⟨13,0⟩ [draft i t]
  (Answer.decideBill .paid p without lot (response priorForty 45)).map (fun q => q.2.net)

def fromIndex (i : Key) (t : Moment) :=
  let p := pay priorForty ⟨13,0⟩ [draft i t]
  (review .paid p without lot (response priorForty 45) []).map (fun q => q.2.net)

theorem snapshot :
    fromIndex 73 ⟨12,2⟩=some 15 ∧ fromIndex 73 ⟨12,1⟩=none ∧
    fromIndex 8 ⟨10,2⟩=none ∧ fromIndex 8 ⟨12,2⟩=some 15 := by
  repeat' first | apply And.intro | rfl

theorem earlier :
    priorForty.x.demand.uid=8 ∧ raw 73 ⟨12,2⟩=none ∧ raw 8 ⟨10,2⟩=some 15 ∧
    bill []=some 15 ∧ bill [draft 73 ⟨12,2⟩]=some 15 ∧
    bill [draft 73 ⟨12,1⟩]=none ∧ bill [draft 8 ⟨10,2⟩]=none ∧
    bill [draft 83 ⟨10,2⟩]=some 15 ∧ bill [draft 83 ⟨9,5⟩]=none ∧
    bill [draft 83 ⟨10,2⟩,draft 83 ⟨11,2⟩]=none ∧
    bill [draft 83 ⟨10,2⟩,draft 83 ⟨12,2⟩]=some 15 ∧
    bill [draft 42 ⟨10,2⟩]=none ∧ bill [draft 34 ⟨10,2⟩]=none ∧
    bill [draft 60 ⟨10,2⟩]=none ∧ bill [draft 71 ⟨10,2⟩]=none := by
  repeat' first | apply And.intro | rfl

theorem threeCuts :
    price [draft 8 ⟨9,4⟩]=none ∧ price [draft 8 ⟨9,6⟩]=some 15 ∧
    paid [draft 8 ⟨9,6⟩]=none ∧ paid [draft 8 ⟨10,1⟩]=none ∧
    paid [draft 8 ⟨10,2⟩]=some 15 ∧ bill [draft 8 ⟨10,2⟩]=none ∧
    price [draft 83 ⟨9,4⟩]=some 15 ∧ paid [draft 83 ⟨9,4⟩]=some 15 := by
  repeat' first | apply And.intro | rfl

def added (n : Nat) (t := Moment.mk 9 6) :=
  {informed with letters:=informed.letters ++ [{Notice.Tests.warn 6 with uid:=n,time:=t}]}

def afterLetter (n : Nat) (t := Moment.mk 9 6) :=
  (verify priorForty (added n t) lot packet []).map (fun q => q.2.used)

theorem afterCash :
    (checkPay priorForty (added 42) lot packet).map (fun q => q.2.used)=some 15 ∧
    Notice.Attendance.acts .paid priorForty (added 42)=none ∧
    afterLetter 42=none ∧ afterLetter 42 ⟨10,1⟩=none ∧ afterLetter 42 ⟨10,2⟩=some 15 ∧
    afterLetter 34=none ∧ afterLetter 8=none ∧ afterLetter 60=none ∧
    afterLetter 61=none ∧ afterLetter 62=none ∧ afterLetter 63=none ∧
    afterLetter 78=some 15 ∧ afterLetter 78 ⟨9,5⟩=none ∧
    afterLetter 78 ⟨9,3⟩=none ∧ afterLetter 78 ⟨9,2⟩=none ∧
    Notice.Attendance.acts .paid priorForty (added 78)=some true ∧
    (estimate (planAt priorForty (added 42)) lot packet []).map Figures.adjusted=some 15 := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.Triangle.Batch.PaperIndex.Tests
