import Dogma.WaitForGrant
set_option autoImplicit false
namespace Dogma.Verification.Company.Hold.Tests
open Trials Redress.Delay

def calendar : Calendar := ⟨real.bond,⟨5,1⟩,[],[]⟩
def directly := {real with handedByPrincipal:=true}
def inDeed := {real with agreementNames:=[91,99]}
def atSix (p : Presentation) (xs : List Notice) (i := 1) (c := calendar) :=
  evaluate grant p c 5 ⟨6,i⟩ xs

theorem papers :
    menu grant real ⟨6,0⟩ [note .sealed]=[.defer,.ask .fromPrincipal,.ask .sealed] ∧
    menu grant real ⟨6,1⟩ [note .sealed]=[] ∧
    menu grant inDeed ⟨6,0⟩ []=[] ∧ menu grant directly ⟨6,0⟩ []=[] ∧
    onlyIdentity directly=true ∧ onlyIdentity inDeed=true ∧
    onlyIdentity {inDeed with person:=98}=false ∧
    onlyIdentity {directly with identified:=false}=false ∧
    onlyIdentity {real with agreementNames:=[98]}=false ∧
    menu grant {real with lawException:=true} ⟨6,0⟩ []=[] := by decide

theorem times :
    lateDebt calendar 5 ⟨6,0⟩=true ∧
    atSix real [note .sealed] 0=some false ∧ atSix real [note .sealed]=some true ∧
    atSix real [note .fromPrincipal]=some true ∧ atSix real [note .selfReport]=some false ∧
    atSix real [{note .sealed with document:=36}]=some false ∧
    atSix real [⟨35,response 98 .sealed⟩]=some false ∧
    atSix real [note .sealed] 1 {calendar with due:=⟨6,1⟩}=some false ∧
    atSix real [note .sealed] 1 {calendar with stops:=[(⟨0,6⟩,⟨6,1⟩)]}=some false ∧
    atSix {real with ready:=false} []=some true ∧
    atSix directly []=some true ∧ atSix inDeed []=some true ∧
    atSix {inDeed with person:=98} []=none ∧
    atSix real [numbered 35]=none ∧
    atSix real [note .sealed,note .sealed] 0=some false ∧
    atSix real [note .sealed,note .sealed]=none ∧
    atSix real [] 1 {calendar with debt:={real.bond with source:=99}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Verification.Company.Hold.Tests
