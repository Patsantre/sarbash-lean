import Dogma.OptionalDemandTests
import Dogma.ReplacementCopy
import Dogma.BeforeWork
import Dogma.LinkedDirectionTests
import Dogma.ExchangeRatioTests
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 23000


namespace Dogma.ChoiceBoundary

namespace Choice
open Dogma.Alternative Dogma.Optional Dogma.Optional.Time Dogma.Optional.Demand

def firstAct : Act := ⟨.doAct,.thing 10,100⟩
def secondAct : Act := ⟨.doAct,.thing 20,40⟩
def clause63 : Pair := ⟨firstAct,secondAct,1⟩
def contract63 : Text :=
  ⟨⟨71,63,1,2,⟨1,0⟩,⟨8,3⟩,[firstAct,secondAct],none,.agreement⟩,.hierarchy clause63,false⟩
def pick (p k : Nat) : Dogma.Optional.Step := ⟨31,63,⟨8,k⟩,⟨71,p,2,secondAct,none⟩⟩
def freeFile : Input := ⟨contract63,clause63,⟨8,3⟩,blank⟩
def receipt (uid : Nat) : Dogma.Optional.Step := ⟨33,63,⟨11,6⟩,⟨71,2,1,secondAct,some uid⟩⟩
def give (k : Nat) : Tender :=
  ⟨pick 1 k,⟨32,63,⟨11,5⟩,⟨71,1,2,.thing 20,40⟩⟩,true,some (receipt 32)⟩
def principalStep : Dogma.Optional.Step := ⟨30,63,⟨6,1⟩,⟨71,1,2,firstAct,none⟩⟩
def leftFile := {freeFile with h := {blank with primary := some principalStep}}
def rightFile := {freeFile with h := {blank with reserve := some principalStep}}
def plusLeft := {leftFile with h := {leftFile.h with reserve := some (pick 1 3)}}
def plusRight := {rightFile with h := {rightFile.h with primary := some (pick 1 3)}}

theorem slotGap :
    Valid leftFile ∧ Valid rightFile ∧ Valid plusLeft ∧ Valid plusRight ∧
    evaluate .deadline leftFile = evaluate .deadline rightFile ∧
    right .deadline rightFile (pick 1 3) = .yes ∧
    mayPropose .deadline leftFile (pick 1 3) = some .yes ∧
    mayPropose .deadline rightFile (pick 1 3) = none ∧
    (evaluate .deadline plusLeft).map Report.canOffer = some .yes ∧
    (evaluate .deadline plusRight).map Report.canOffer = some .yes := by
  refine ⟨(ready_iff ..).mp rfl,(ready_iff ..).mp rfl,
          (ready_iff ..).mp rfl,(ready_iff ..).mp rfl,?_⟩
  repeat' first | apply And.intro | rfl



def byTwenties : Instalments.Policy :=
  ⟨true,false,false,[⟨.terms,71,some 8,some 20⟩],.paragraph,.ordinary⟩
def partTender : Tender := {units (give 1) 20 with
  offer := {(units (give 1) 20).offer with time := ⟨8,2⟩}
  acceptance := none}
def partFile : Input := {freeFile with h := {blank with tender := some partTender}}
def subject63 := owes contract63.terms clause63.backup

theorem agreedPart :
    Valid partFile ∧ mayPropose .deadline partFile partTender.start = some .yes ∧
    partTender.offer.what.units = 20 ∧ subject63.units = 40 ∧
    Instalments.mustTake byTwenties subject63 partTender.offer = true ∧
    Instalments.mustTake {byTwenties with provisions := []} subject63 partTender.offer = false ∧
    (evaluate .deadline partFile).map Report.mustAccept = some .no ∧
    (evaluate .deadline partFile).map Report.inTime = some true := by
  refine ⟨(ready_iff ..).mp rfl,?_⟩
  repeat' first | apply And.intro | rfl



def raised : Input := {partFile with h := {blank with tender := some (units partTender 40)}}
theorem amountGate (r : Rule) :
    Valid partFile ∧ mayPropose r partFile partTender.start = some .yes ∧
    Qualifies (owes partFile.a partFile.z.backup) partTender.offer ∧
    Instalments.Due byTwenties (owes partFile.a partFile.z.backup) partTender.offer ∧
    correct partFile.a partFile.z partFile.t (units partTender 40) = true ∧
    (evaluate r partFile).map Report.mustAccept = some .no ∧
    (evaluate r raised).map Report.mustAccept = some .yes := by
  refine ⟨agreedPart.1,?_,(direct_iff ..).mp rfl,(Instalments.must_iff ..).mp rfl,rfl,?_,?_⟩
  all_goals cases r <;> rfl



theorem sameAct (r : Rule) :
    principalBegun leftFile.a leftFile.z leftFile.h = true ∧
    principalBegun rightFile.a rightFile.z rightFile.h = true ∧
    evaluate r leftFile = evaluate r rightFile ∧
    candidate leftFile (pick 1 3) = true ∧ candidate rightFile (pick 1 3) = false ∧
    mayPropose r leftFile (pick 1 3) = some .yes ∧ mayPropose r rightFile (pick 1 3) = none ∧
    (evaluate r plusRight).map Report.canOffer = some .yes := by
  cases r <;> repeat' first | apply And.intro | rfl

end Choice
end Dogma.ChoiceBoundary
