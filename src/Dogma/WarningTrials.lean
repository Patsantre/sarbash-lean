import Dogma.PublicPriority
set_option autoImplicit false
namespace Dogma.Secondary.Warning.Trials
open Dogma.Secondary.Trials Special

def stage : Process := ⟨basic 100,22,⟨13,1⟩,100,none⟩
def caseFile : Process := {stage with suit:=some (23,⟨14,1⟩)}
def money (n : Nat) : Item Delivery := ⟨40,17,⟨18,1⟩,⟨7,3,1,.money 1,n⟩⟩
def proof (day recipient : Nat) (pos := 1) : DeliveryRecord :=
  ⟨30,17,⟨day,pos⟩,⟨3,recipient,22⟩⟩
def summoned : DeliveryRecord := ⟨31,17,⟨15,1⟩,⟨3,2,23⟩⟩
def poor (n := 70) : Evidence := ⟨true,n,false,true⟩
def endAt : Moment := ⟨22,1⟩
def scenario (p : Process) (ls rs : List DeliveryRecord) (f := poor 70)
    (e := money 100) (t := endAt) (k := Policy.usual) (w := Test.both) :=
  recover p w k t e ls rs f

def table (notice recipient price : Nat) :=
  ((scenario stage [proof notice recipient] [] (poor price)).join).map fun z =>
    [z.gross,if z.mayObject then z.gross else 0,z.challenged,z.net]

theorem letters :
    table 14 2 70 = some [100,0,0,100] ∧
    table 17 2 50 = some [100,0,0,100] ∧
    table 18 2 70 = some [100,100,30,70] ∧
    table 14 9 70 = some [100,100,30,70] ∧
    table 12 2 70 = some [100,100,30,70] ∧
    table 0 2 50 = some [100,100,50,50] ∧
    duties stage ⟨18,1⟩ [proof 18 2 0] [] = true ∧
    duties stage ⟨18,1⟩ [proof 18 2 1] [] = false ∧
    duties stage ⟨18,1⟩ [proof 13 2 2] [] = true ∧
    duties stage ⟨18,1⟩ [{proof 17 2 with what:=⟨3,2,23⟩}] [] = false := by decide

def notified := [proof 14 2]

theorem duplicates :
    scenario caseFile notified [{summoned with uid:=30}] = none ∧
    scenario caseFile notified [{summoned with uid:=40}] = none ∧
    scenario caseFile notified [{summoned with uid:=23}] = none ∧
    scenario caseFile [proof 14 2,proof 16 2] [summoned] = none ∧
    scenario {caseFile with callId:=23} notified [summoned] = none ∧
    scenario caseFile [proof 15 2] [summoned] = some (some ⟨.recourse,3,2,40,100,false,0,100⟩) := by decide

theorem objection :
    scenario caseFile notified [] = some (some ⟨.recourse,3,2,40,100,true,30,70⟩) ∧
    scenario caseFile notified [summoned] = some (some ⟨.recourse,3,2,40,100,false,0,100⟩) ∧
    scenario caseFile [] [summoned] = some (some ⟨.recourse,3,2,40,100,true,30,70⟩) ∧
    scenario caseFile notified [] (w:=.letterOnly) = some (some ⟨.recourse,3,2,40,100,false,0,100⟩) ∧
    scenario caseFile notified [{summoned with what:=⟨3,2,22⟩}] =
      some (some ⟨.recourse,3,2,40,100,true,30,70⟩) ∧
    scenario caseFile notified [] {poor 70 with exercised:=false} =
      some (some ⟨.recourse,3,2,40,100,true,0,100⟩) ∧
    scenario caseFile notified [] {poor 70 with oldDefence:=false} =
      some (some ⟨.recourse,3,2,40,100,false,0,100⟩) ∧
    scenario caseFile notified [summoned] {poor 70 with reduced:=true} (money 70) =
      some (some ⟨.recourse,3,2,40,70,false,0,70⟩) ∧
    scenario caseFile notified [] {poor 70 with reduced:=true} =
      some (some ⟨.recourse,3,2,40,70,true,0,70⟩) ∧
    scenario caseFile [] [] (e:=money 80) = some (some ⟨.recourse,3,2,40,80,true,10,70⟩) := by decide

def secure (b : Bool) := {stage with obligation:={stage.obligation with basis:=.security b}}
theorem relationship :
    scenario (secure false) [] [] = some (some ⟨.assigned,3,2,40,100,false,0,100⟩) ∧
    scenario {secure false with obligation:={(secure false).obligation with effective:=false}}
      [] [] = some none ∧
    scenario {secure true with obligation:={(secure true).obligation with opened:=⟨13,2⟩}}
      [] [] = some none := by decide

theorem priority :
    scenario stage [] [] (t:=⟨18,0⟩) = some none ∧
    scenario stage [] [] (e:=money 0) = some none ∧
    scenario stage [] [] (e:={money 100 with what:=⟨7,2,1,.money 1,100⟩}) = some none ∧
    scenario stage [] [] (e:={money 100 with what:=⟨7,3,4,.money 1,100⟩}) = some none ∧
    scenario stage [] [] (k:=.unresolved) = none ∧ scenario stage [] [] (k:=.denied) = some none ∧
    scenario (secure true) [] [] = some (some ⟨.assigned,3,2,40,100,false,0,100⟩) ∧
    route (.security false) .usual = some (some .assigned) ∧
    scenario (secure true) [] [] (k:=.replacement .recourse) =
      some (some ⟨.recourse,3,2,40,100,true,30,70⟩) := by decide

def unit : Estate := ⟨.institution,3,100,100,0⟩
def award (n proved : Nat) : Grant := ⟨7,1,3,⟨12,0⟩,⟨17,9⟩,n,proved == 1⟩
def allow (day special quantity proved : Nat) (available := 0) :=
  net (basic 100) due ⟨day,3⟩ none
    (if special = 1 then .replaceCall (award quantity proved) else .general) available

theorem rules :
    owner .together (basic 100) unit = false ∧ owner .either (basic 100) unit = true ∧
    owner .together (basic 100) {unit with attachable:=99,exempt:=200} = true ∧
    owner .together (basic 100) {unit with attachable:=99,refused:=0} = false ∧
    owner .either (basic 100) {unit with attachable:=99,refused:=0} = true ∧
    owner .together (basic 100) {unit with kind:=.publicCompany,attachable:=99} = true ∧
    owner .together (basic 100) {unit with owner:=9,attachable:=99} = false ∧
    allow 11 1 70 1 = some 0 ∧ allow 12 1 70 1 = some 70 ∧ allow 17 1 70 1 = some 70 ∧
    allow 18 1 70 1 = some 0 ∧ allow 12 0 70 1 = some 0 ∧ allow 12 1 70 0 = some 0 ∧
    allow 12 1 130 1 = some 100 ∧ allow 12 1 70 1 25 = some 45 ∧
    net (basic 100) due ⟨12,3⟩ none (.maximum 70) 0 = some 0 ∧
    net (basic 100) due ⟨12,3⟩ none .unknown 0 = none := by decide

end Dogma.Secondary.Warning.Trials
