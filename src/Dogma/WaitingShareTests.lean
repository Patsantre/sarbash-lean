import Dogma.WaitingTransfer
set_option autoImplicit false
namespace Dogma.Verification.CitizenWait.Share.Examples
open Redress.Delay
open Company (Grant Notice)
open Company.Hold (Step)

def bond : Bond := ⟨71,81,91,.agreement,1,2,.doAct,.money 1,100⟩
def atDay (d : Nat) : Moment := ⟨d,0⟩
def letter (m : Method) (who := 3) : Notice :=
  ⟨35,⟨42,81,atDay 8,⟨2,1,who,71,m⟩⟩⟩
def file (org : Bool) : File :=
  let g : Grant := ⟨35,2,org,false,true,bond,3,if org then 6 else 2,atDay 2,
    if org then [⟨2,6,atDay 1,some (atDay 4)⟩] else [],none,true⟩
  let p : Presentation := ⟨bond,3,3,true,atDay 5,.simple,.yes,org,false,false,[],true⟩
  ⟨g,p,!org,.document,[],[letter .fromPrincipal],⟨bond,atDay 5,[],[]⟩⟩

def moves : List Step := [.defer,.ask .fromPrincipal,.ask .sealed]
def six := atDay 6
def eight := atDay 8

def withSig (org : Bool) (s : Evidence) :=
  {file org with p := {(file org).p with authenticSignature := s}}

def pay (n : Nat) : Item Delivery := ⟨51,81,six,⟨71,1,3,.money 1,n⟩⟩
def seven := atDay 7
def back : Moment := ⟨7,1⟩
def pause : List Gap := [⟨seven,back⟩]

theorem paid (org : Bool) :
    let f := file org
    let e := pay 100
    let c := posted f e seven true
    Suitable f e seven ∧
    Recipient.routed .author (Company.file f.p (authority f e true)) e [] seven =
      some ⟨100,0,0⟩ ∧
    menu c seven = moves ∧ checkAt true f e pause 99 true seven =
      some ⟨⟨100,0,0⟩,[],some false⟩ := by
  intro f e c
  have ok : Suitable f e seven := (matchAt_iff ..).mp (by cases org <;> rfl)
  refine ⟨ok,?_,?_,?_⟩
  · rw [routed f e seven true ok rfl]
    cases org <;> rfl
  all_goals cases org <;> rfl

theorem partialPay (org : Bool) :
    let seen := checkAt true (file org) (pay 60) pause
    seen 59 true ⟨5,1⟩ = some ⟨⟨0,100,0⟩,moves,some false⟩ ∧
    seen 59 true six = some ⟨⟨60,40,0⟩,[],some false⟩ ∧
    seen 60 true six = some ⟨⟨60,40,0⟩,moves,some false⟩ ∧
    seen 99 true seven = some ⟨⟨60,40,0⟩,moves,some true⟩ ∧
    checkAt false (file org) (pay 60) pause 99 true seven =
      some ⟨⟨60,40,0⟩,moves,some false⟩ ∧
    seen 99 true back = some ⟨⟨60,40,0⟩,moves,some false⟩ ∧
    seen 99 true eight = some ⟨⟨60,40,0⟩,[],some true⟩ := by
  cases org <;> repeat' first | apply And.intro | rfl

theorem sameSignature (org : Bool) :
    let ts := [six,seven]
    views true (withSig org .unknown) (pay 60) pause 59 ts =
      [(false,[some ⟨⟨0,100,0⟩,moves,some false⟩,some ⟨⟨0,100,0⟩,moves,some true⟩]),
       (true,[some ⟨⟨60,40,0⟩,[],some false⟩,some ⟨⟨60,40,0⟩,[],some false⟩])] ∧
    views true (withSig org .conflict) (pay 60) pause 59 ts = [] := by
  cases org <;> constructor <;> rfl

theorem badEntry (org : Bool) :
    let f := file org
    let e := pay 60
    let wrong := {e with what := {e.what with recipient := 9}}
    checkAt true f wrong pause 99 true seven = none ∧
    checkAt true f {e with uid := 35} pause 99 true seven = none ∧
    checkAt true f {e with deal := 98} pause 99 true seven = none ∧
    checkAt true f {e with uid := 42} pause 99 true seven =
      some ⟨⟨60,40,0⟩,moves,some true⟩ ∧
    checkAt true f {e with uid := 42} pause 99 true eight = none := by
  cases org <;> repeat' first | apply And.intro | rfl

end Dogma.Verification.CitizenWait.Share.Examples
