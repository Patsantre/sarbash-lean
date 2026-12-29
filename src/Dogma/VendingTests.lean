import Dogma.Vending
set_option autoImplicit false
namespace Dogma.Timing.Vending.Tests
def tea : Sale := ⟨5,10,20,41,6,80⟩
def paid : Item Receipt := ⟨7,5,⟨100,2⟩,⟨tea,80,true⟩⟩
def out (minute : Nat) (order:=1) : Item Release :=
  ⟨8,5,⟨minute,order⟩,⟨tea,7,true⟩⟩
def atEnd (xs : List (Item Release)) (a := paid) (m := 130) :=
  check ⟨tea,a,xs,true⟩ ⟨m,3⟩ (some 3)
def sale (s : Sale) := atEnd [{out 102 with what:=⟨s,7,true⟩}]
theorem clock :
    atEnd [] paid 103=some ⟨false,false⟩ ∧
    atEnd []=some ⟨false,true⟩ ∧
    atEnd [out 100 1]=some ⟨false,true⟩ ∧
    atEnd [out 100 2]=none ∧
    atEnd [out 100 3]=some ⟨true,false⟩ ∧
    atEnd [out 103]=some ⟨true,false⟩ ∧
    atEnd [out 104]=some ⟨true,true⟩ ∧
    atEnd [out 131]=some ⟨false,true⟩ ∧
    atEnd [out 103,out 131]=some ⟨true,false⟩ ∧
    atEnd [out 103,out 104]=none ∧
    atEnd [{out 102 with uid:=7}]=none := by decide

theorem ticket :
    sale tea=some ⟨true,false⟩ ∧
    sale {tea with buyer:=21}=some ⟨false,true⟩ ∧
    sale {tea with seller:=11}=some ⟨false,true⟩ ∧
    sale {tea with machineId:=42}=some ⟨false,true⟩ ∧
    sale {tea with product:=7}=some ⟨false,true⟩ ∧
    atEnd [{out 102 with what:=⟨tea,8,true⟩}]=some ⟨false,true⟩ ∧
    atEnd [{out 102 with what:=⟨tea,7,false⟩}]=some ⟨false,true⟩ ∧
    atEnd [] {paid with what:=⟨tea,79,true⟩}=none ∧
    atEnd [] {paid with what:=⟨tea,80,false⟩}=none ∧
    atEnd [] {paid with what:=⟨{tea with buyer:=21},80,true⟩}=none ∧
    check ⟨tea,paid,[],false⟩ ⟨130,2⟩ (some 3)=none ∧
    check ⟨tea,paid,[],true⟩ ⟨130,2⟩ none=none := by decide
end Dogma.Timing.Vending.Tests
