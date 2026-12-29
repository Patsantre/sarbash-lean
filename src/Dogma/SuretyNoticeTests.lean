import Dogma.SuretyNotice

set_option autoImplicit false
namespace Dogma.Personal.NewParty.Exact.Check
open Assumption.Protection Life.Surety

def oneDay : Course := ⟨{alert with dispatch:=7,delivered:=7},⟨7,0⟩,1,2⟩
def givenAt (d p : Nat) : Answer := ⟨respond d,p⟩
def later : Course := ⟨alert,⟨1,0⟩,1,3⟩
def showAt (v : Clock) (x : Course) (u : Moment) (r : Answer) :=
  decision .fixed v x u [] [r]

theorem withinDay :
    showAt .dispatch oneDay ⟨7,2⟩ (givenAt 7 3)=some .waiting ∧
    showAt .dispatch oneDay ⟨7,3⟩ (givenAt 7 3)=some .stays ∧
    showAt .receipt oneDay ⟨7,3⟩ (givenAt 7 3)=some .stays ∧
    showAt .receipt oneDay ⟨7,3⟩ (givenAt 7 2)=some .waiting ∧
    showAt .dispatch oneDay ⟨7,3⟩ (givenAt 7 1)=some .waiting ∧
    showAt .dispatch oneDay ⟨12,8⟩ (givenAt 12 9)=some .waiting ∧
    showAt .receipt oneDay ⟨12,9⟩ (givenAt 12 9)=some .stays ∧
    showAt .dispatch oneDay ⟨13,0⟩ (givenAt 13 0)=some .gone ∧
    showAt .receipt oneDay ⟨13,0⟩ ⟨{respond 7 with transfer:=7},3⟩=some .gone := by
  repeat' first | apply And.intro | rfl

def inverted := {oneDay with notice:={alert with dispatch:=10,delivered:=7}}

theorem invalid :
    consent .dispatch inverted.notice [respond 8]=false ∧
    consent .receipt inverted.notice [respond 8]=false ∧
    showAt .dispatch inverted ⟨11,0⟩ (givenAt 8 1)=none ∧
    showAt .receipt {oneDay with sentAt:=3} ⟨11,0⟩ (givenAt 7 4)=none ∧
    showAt .dispatch {oneDay with transfer:=⟨7,3⟩} ⟨11,0⟩ (givenAt 7 4)=none ∧
    showAt .dispatch later ⟨10,0⟩ (givenAt 9 3)=some .gone ∧
    showAt .receipt later ⟨10,0⟩ (givenAt 9 3)=some .stays := by
  repeat' first | apply And.intro | rfl

def prepared (v : Membership) (p : Nat) :=
  decision v .dispatch {oneDay with transfer:=⟨7,1⟩} ⟨13,0⟩
    [⟨{group with issued:=7},p⟩] []

theorem inAdvance :
    prepared .fixed 0=some .gone ∧
    prepared .moving 0=some .stays ∧
    prepared .moving 1=some .gone ∧
    prepared .moving 2=some .gone := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.NewParty.Exact.Check
