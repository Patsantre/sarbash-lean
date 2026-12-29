import Dogma.FormAndRecord
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
namespace Dogma.Cession.Form.Trials
open Cession.Trials Cession.Archive Obligations.ClaimTransfer Obligations.ClaimTransfer.Formality
def instrument : Reference Key Person := ⟨17,11,3,6,some [7]⟩
def atFive := {m with date:=⟨5,0⟩}
def file := {Mail.Archive.ledger 100 [] [] with proposal:=proposal atFive (.agreement true true)}
def level : Nat → Level | 0 => .oral | 1 => .written | _ => .notarial
def proof : Nat → Medium | 0 => .oral | 1 => .paper true | _ => .notarized true true
def record (source law terms actual : Nat) (ref := instrument) : FileFacts Key Person :=
  {source:=17,originalForm:=some (level source),independentMinimum:=level law,
   agreedForConclusion:=level terms,agreed:=⟨5,0⟩,completeThrough:=⟨12,0⟩,
   instruments:=[⟨ref,⟨5,0⟩,⟨6,0⟩,proof actual⟩],formSettledOn:=some ⟨7,0⟩}
def evidence (f : FileFacts Key Person) (day : Nat) : Option (List Nat) := do
  let .ok a := f.review 17 file.proposal ⟨day,0⟩ | none
  let ans := match a.status with
    | .compliant => 1
    | .invalid => 2
    | .notConcluded => 3
    | .evidenceMissing => 4
    | _ => 5
  let holder ← match f.fileThrough 17 file ⟨5,0⟩ ⟨day,0⟩ with
    | .error .formEvidence => some 0
    | .ok q => match q.onTransfer with | .ok a => some a.holder | _ => none
    | _ => none
  some [rank a.minimum,rank a.observed,ans,holder]

def form (seen source law terms actual : Nat) := evidence (record source law terms actual) seen

def action : Nat → EntryKind | 1 => .registered | 2 => .application | _ => .orderToRegister
def knew : Nat → Knowledge
  | 0 => .neitherKnewNorShouldKnow
  | 1 => .knewOrShouldKnow
  | _ => .unresolved

def reg (kind k date : Nat) (ref := instrument) (exception := (Publicity.ordinary : Publicity Key)) :=
  {record 1 1 0 1 with originalRegistry:=some 8,publicity:=exception,entries:=[⟨ref,k,action kind,⟨date,0⟩⟩]}

def evaluate (f : FileFacts Key Person) (day knowledge : Nat) : Option (List Nat) := do
  let .ok doc := f.fileThrough 17 file ⟨10,0⟩ ⟨10,0⟩ | none
  let .ok q := doc.onTransfer | none
  let third : Reliance Person Key := ⟨8,17,7,⟨day,0⟩,knew knowledge⟩
  let k ← match f.effectOn file third ⟨10,0⟩ with
    | .ok .registered => some 1
    | .ok .protectedThirdParty => some 2
    | .ok .informedThirdParty => some 3
    | .ok .knowledgeEvidence => some 4
    | .error .chronology => some 5
    | .ok .registrationNotRequired => none
    | _ => none
  some [q.holder,k,(k==1 || k==3).toNat]
def third (kind k date bought knowledge : Nat) := evaluate (reg kind k date) bought knowledge

theorem evidenceMissing :
    form 5 2 1 0 2 = some [2,0,4,0] ∧ form 6 2 1 0 2 = some [2,2,1,6] ∧
    form 6 2 1 0 1 = some [2,1,4,0] ∧ form 8 2 1 0 1 = some [2,1,2,3] ∧
    form 8 1 1 1 0 = some [1,0,3,3] ∧ form 8 1 1 0 0 = some [1,0,4,0] ∧
    form 8 1 1 0 2 = some [1,2,1,6] ∧
    evidence (record 2 1 0 2 {instrument with rights:=some [8]}) 6 = some [2,0,4,0] := by
  repeat' first | apply And.intro | rfl

theorem thirdParty :
    third 1 8 8 8 0 = some [6,1,1] ∧ third 1 8 8 7 0 = some [6,2,0] ∧
    third 1 8 4 8 1 = some [6,5,0] ∧ third 1 9 8 8 1 = some [6,3,1] ∧
    third 2 8 8 8 0 = some [6,2,0] ∧ third 3 8 8 8 2 = some [6,4,0] ∧
    evaluate (reg 1 8 8 {instrument with contract:=14}) 8 0 = some [6,2,0] ∧
    evaluate (reg 1 8 8 {instrument with assignor:=9}) 8 0 = some [6,2,0] := by
  repeat' first | apply And.intro | rfl

theorem sourceRecord (recorded : Option Key) :
    registry .required ⟨some 8,recorded,.ordinary⟩ = some (some 8) ∧
    fits .minimum (.deal .notarial true) .notarial = some true := by
  constructor <;> rfl
end Dogma.Cession.Form.Trials
