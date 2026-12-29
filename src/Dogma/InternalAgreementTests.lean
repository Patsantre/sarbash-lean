import Dogma.InternalAgreement
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Plural.ShareBack.Contract.Tests
open Pair Trials
def useOf (t : Moment) (u : Pact) : Deed := ⟨loan.file,10,t,u⟩
def afterPay := useOf ⟨2,5⟩ (.personal basket)
def beforePay := useOf ⟨1,5⟩ (.personal [(11,.give 7),(12,.serve 8)])
def mark (d : Deed) (p : Person) : Acceptance := ⟨p,d.startAt,d⟩
def allThree (d : Deed) := [mark d 11,mark d 10,mark d 12]
def read (d : Deed) (xs : List Acceptance) (t : Moment := ⟨2,5⟩) (es := paid) :=
  inside loan t es d xs .yes

theorem articles :
    read afterPay (allThree afterPay)=some (.duties basket) ∧
    read afterPay (allThree afterPay) issue=none ∧
    read afterPay (mark afterPay 20::allThree afterPay)=some (.duties basket) ∧
    read afterPay [mark afterPay 10,mark afterPay 20,mark afterPay 11]=none ∧
    read afterPay [mark afterPay 10,mark afterPay 11,mark beforePay 12]=none ∧
    read afterPay [mark afterPay 10,mark afterPay 11,⟨12,⟨2,6⟩,afterPay⟩]=none ∧
    read afterPay (allThree afterPay) ⟨2,5⟩ (paid++[wire 4 11 10 1])=none ∧
    read beforePay (allThree beforePay) issue=some (.duties [(11,.give 7),(12,.serve 8)]) ∧
    read beforePay (allThree beforePay) ⟨2,1⟩=some .outsideSingle := by decide

def twosome (u : Pact) : Deed := ⟨Passive.Trials.flat.file,10,⟨2,3⟩,u⟩
def note (n : Key) := twosome (.personal [(11,.loan 50 n)])
def clear (n : Key) :=
  inside Passive.Trials.flat issue [wire 1 10 20 100] (note 44) [mark (note 44) 10,mark (note n) 11] .yes
def divide := twosome (.price [(11,50),(10,50)])
def adjust (es : List Passive.Step) :=
  pair Passive.Trials.flat issue es divide [mark divide 10,mark divide 11] 11 true

theorem loanAndPair :
    clear 44=some (.duties [(11,.loan 50 44)]) ∧ clear 45=none ∧
    adjust (payments 40 60)=some ⟨10,0⟩ ∧ adjust (payments 40 59)=none ∧
    adjust (payments 40 60++[wire 3 10 11 1])=none := by decide
end Dogma.Plural.ShareBack.Contract.Tests
