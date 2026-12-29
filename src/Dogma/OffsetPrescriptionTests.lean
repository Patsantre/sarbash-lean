import Dogma.OffsetPrescription
import Dogma.OffsetOpinionTests
import Dogma.OffsetSides
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5400000
namespace Dogma.Offset.Hearing.Opinion.Limit.Trials
open Opinion.Trials (entry full)
open Hearing.Examples (normal atDay)
open Veto.Examples (rotate)
open Obligations.ClaimTransfer (ExerciseTerms)

def claim (i : Nat) (a b : Option Moment) : File :=
  let d := normal.d
  {normal with d:={d with
    active:={d.active with expiry:=a}
    passive:={d.passive with expiry:=b}
    notice:={d.notice with what:={d.notice.what with received:=some ⟨3,i⟩}}}}

def compare (f : File) (x:=full) :=
  (debit (mode .author) (entry f) x ⟨3,8⟩,debit (mode .both) (entry f) x ⟨3,8⟩)
def last := some (Moment.mk 3 1)

theorem order :
    compare (claim 0 none last)=(8,8) ∧
    compare (claim 1 none last)=(8,8) ∧
    compare (claim 2 none last)=(8,0) ∧
    compare (rotate (claim 2 none last) 44)=(0,0) ∧
    compare (claim 1 last none)=(8,8) ∧
    compare (claim 2 last none)=(0,0) ∧ compare (claim 2 last last)=(0,0) ∧
    compare (claim 2 none last) {full with obstacle:=true}=(0,0) ∧
    compare {claim 2 none last with prohibited:=true}=(0,0) := by
  repeat' first | apply And.intro | rfl

def suit (plea : Option Nat) : ExerciseTerms :=
  {maturity:=.fixed ⟨2,2,Nat.le_refl _⟩, firstDayTimeBarred:=some 3, pleadedOn:=plea}
def active := claim 1 (some (atDay 2)) none
theorem judicial :
    compare active=(0,0) ∧
    (suit none).onDay 3=.enforceable ∧ (suit (some 3)).onDay 3=.timeBarred ∧
    (suit (some 4)).onDay 3=.enforceable ∧ (suit (some 4)).onDay 4=.timeBarred ∧
    (suit (some 2)).onDay 2=.enforceable ∧
    Ready (suit (some 3)) 3 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨2,2,Nat.le_refl _⟩,rfl,by decide⟩

end Dogma.Offset.Hearing.Opinion.Limit.Trials
