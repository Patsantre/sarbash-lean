import Dogma.OffsetExpense
import Dogma.OffsetRecourseTests
set_option autoImplicit false
set_option maxHeartbeats 6100000
namespace Dogma.Plural.Against.Timeline.Tests
open Passive ShareBack
open Against.Trials (work)
open Contract.Tests (allThree beforePay)

def each (q : Inquiry) (xs : List Contract.Acceptance := []) (c := Evidence.yes) (own := Evidence.yes) :=
  (initialShares q own c .ordinary xs).map fun z => (z.each,z.people,z.together)
def cutoff (es : List Step) (s := Speaker.borrower) := query (work 1200 s) es
def almost (s : Speaker) := query {work 1200 s with loan:=ShareBack.Trials.charge 1000 199}
def service (i : Nat) :=
  let e := contributionBy i 11 1
  {e with what:={e.what with act:=.paid 11 10 (.work 33) 1}}

theorem exactShares :
    funds (almost .borrower)=some (0,1,1199,0,0,0,0) ∧
    each (almost .borrower)=some (⟨1199,3⟩,[11,12],⟨2398,3⟩) ∧
    each (almost .lender)=each (almost .borrower) ∧
    redistribution (almost .borrower) .yes .ordinary=none ∧
    each (cutoff [loan 2 1199])=some (⟨1200,3⟩,[11,12],⟨2400,3⟩) ∧
    each (cutoff [loan 2 1199] .lender)=each (cutoff []) ∧
    each (cutoff [loan 2 1199 11])=none ∧
    each (cutoff []) [] .unknown=none ∧
    each (cutoff []) [] .yes .unknown=none ∧
    distribute [service 2]=none ∧ distribute [service 3]=none ∧
    distribute [service 4]=distribute [] ∧
    distribute [contributionBy 2 11 30]=none ∧
    distribute [contributionBy 4 11 30]=distribute [] ∧
    each (cutoff [service 2])=none ∧
    each (cutoff [service 3])=none ∧
    each (cutoff [service 4])=each (cutoff []) ∧
    each (cutoff [contributionBy 2 11 30])=none ∧
    each (cutoff [contributionBy 4 11 30])=each (cutoff []) := by
  repeat' first | apply And.intro | rfl

def future := {beforePay with startAt:=⟨3,4⟩}
def effectOf (es : List Step) (d : Contract.Deed) :=
  signedExpense (cutoff es) .yes d (allThree d)

theorem documents :
    each (cutoff []) (allThree beforePay)=none ∧
    effectOf [] beforePay=some (.duties [(11,.give 7),(12,.serve 8)]) ∧
    effectOf [loan 2 400] beforePay=effectOf [] beforePay ∧
    effectOf [service 2] beforePay=none ∧
    effectOf [service 4] beforePay=effectOf [] beforePay ∧
    effectOf [] {beforePay with payer:=11}=none ∧
    signedExpense (cutoff []) .yes beforePay (allThree future)=none ∧
    effectOf [] future=none ∧
    each (cutoff []) (allThree future)=each (cutoff []) ∧
    signedExpense (cutoff []) .yes beforePay []=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Against.Timeline.Tests
