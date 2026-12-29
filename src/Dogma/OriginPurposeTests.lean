import Dogma.PurposeEvidence
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Origin.Purpose.Tests
open Rescue

def vote (p : Person) (k : Evidence) : Declaration := ⟨p,1,none,.create b,k⟩
def y := vote 10 .yes
def t := vote 20 .yes
def make := lawfully signed none (.create b)
def witness := confirm signed none (.create b)
def release : Declaration := ⟨10,0,some b,.offset 4,.yes⟩

theorem consent :
    make [y,t]=some (.established b) ∧
    make [y]=none ∧ witness [y]=.unknown ∧
    witness [y,vote 20 .no]=.no ∧
    witness [y,t,vote 20 .no]=.conflict ∧
    witness [y,{t with version:=2}]=.unknown ∧
    witness [y,{t with target:=.create {b with units:=5}}]=.unknown ∧
    witness [y,{t with before:=some b}]=.unknown ∧
    witness [y,vote 21 .yes]=.unknown ∧
    lawfully alone (some b) (.offset 4) [release]=none ∧
    lawfully {alone with permissionByLaw:=true} (some b) (.offset 4) [release]=some .ended ∧
    lawfully {alone with permissionByLaw:=true} (some b) (.offset 4)
      [{release with target:=.offset 3}]=none := by decide

def dog (motivated : Bool) (atTime : Moment) : File :=
  {common 10 with
    support:=some ⟨2,7,⟨3,2⟩,⟨10,2,20,⟨3,2⟩,17,motivated⟩⟩
    back:=some ⟨2,20,⟨7,3⟩⟩
    cutoff:=atTime}

def ad (k : Evidence) : Published := ⟨⟨1,7,⟨1,1⟩,⟨20,2,⟨1,1⟩,30⟩⟩,k⟩

def ask (j : Bool) (t : Nat) (w : Published) :=
  let v := entitlements (dog j ⟨7,t⟩) w
  (v.1,owed 10 v.2.1,owed 10 v.2.2)

theorem sameCare :
    ask false 2 (ad .yes)=(.yes,30,0) ∧
    ask false 3 (ad .yes)=(.yes,30,17) ∧
    ask true 3 (ad .yes)=(.yes,30,17) ∧
    ask true 3 (ad .no)=(.no,0,17) ∧
    ask false 3 (ad .unknown)=(.unknown,0,17) ∧
    ask true 3 (ad .conflict)=(.conflict,0,17) ∧
    ask false 3 {(ad .yes) with offer:={ (ad .yes).offer with uid:=17}}=(.unknown,0,17) ∧
    raw .explanation ⟨true,.conduct,.none⟩ true=none ∧
    raw .quote ⟨true,.conduct,.otherLaw⟩ false=none ∧
    raw .explanation ⟨true,.conduct,.otherLaw⟩ false=some .statute := by decide
end Dogma.Origin.Purpose.Tests
