import Dogma.PledgeEnding
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 6700000
namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance.Ending.Cases
open Sample

def record : Later :=
  ⟨Inheritance.Trial.data,none,Collateral.Trial.matter 10 5 5,⟨10,5⟩,false⟩
def original := Collateral.Trial.collateral 10
def a := before record original ⟨0,2⟩ ⟨1,2⟩ .yes
def both : Deed := ⟨deed,⟨1,2⟩,⟨1,3⟩⟩
def held := {a with original:={original with lien:={original.lien with provider:=2}}}
def when_ := Moment.mk 1 3
def cases (d : Deed) (n := 3) :=
  (accepted record original ⟨0,2⟩ ⟨1,2⟩ .yes d .start Lost.law (expected n) .shortfall).map
    fun z => (z.1.byLaw,z.1.payable,z.2.byLaw,z.2.payable)

theorem veto :
    atDate a both when_=some (when_,zeroed a) ∧
    atDate a {both with text:={deed with surety:=.yes}} when_=some (when_,zeroed a) ∧
    atDate a both ⟨1,2⟩=none ∧
    atDate a {both with acceptedK:=⟨1,4⟩} ⟨2,0⟩=none ∧
    atDate a {both with text:={deed with assentOwner:=false}} when_=none ∧
    atDate a {both with text:={deed with assentK:=false}} when_=none ∧
    atDate a {both with text:={deed with debt:=8}} when_=none ∧
    atDate a {both with text:={deed with collateral:=8}} when_=none ∧
    atDate a {both with text:={deed with lender:=2}} when_=none ∧
    atDate held {both with text:={deed with owner:=2}} when_=none ∧
    atDate {a with live:=.unknown} both when_=none ∧
    atDate a {both with text:={deed with otherConditions:=false}} when_=none := by
  repeat' first | apply And.intro | rfl
theorem effect :
    cases both=[(3,some 2,3,some 2)] ∧
    cases both 0=[(0,some 5,0,some 5)] ∧
    cases {both with text:={deed with surety:=.unknown}}=[(3,some 2,3,some 2)] ∧
    cases {both with text:={deed with assentOwner:=false}}=[] ∧
    cases {both with acceptedOwner:=⟨2,0⟩}=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Collateral.Damage.Reliance.Ending.Cases
