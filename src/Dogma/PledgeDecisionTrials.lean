import Dogma.PledgeDecision
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Personal.Transfer.Collateral.Damage.Trial

open Denial

def atPos (k : Nat) (n := 5) (who := 2) :=
  let i := active (fourth 3) fun _ => true
  let f := i.file
  let p := f.payment
  {i with offer:=(requestAt n who ⟨2,k⟩ ⟨2,2⟩).offer,
          file:={f with payment:={p with i:={p.i with effectiveFrom:=2}}},
          facts:={i.facts with starts:=⟨2,1⟩}}

def three (i : Input) :=
  [Timing.allRefusals,.atRefusal,.bothActs].map fun v => result i .alsoLiability v
def problem := {all with now:=all.old, offer:=(requestAt 5).offer}

def atThree (i : Input) (n := 2) :=
  [Timing.allRefusals,.atRefusal,.bothActs].map fun v => Denial.read i v .alsoLiability ⟨2,n⟩

theorem begins :
    atThree (atPos 0)=[none,none,none] ∧
    atThree (atPos 1) 1=[none,none,none] ∧
    atThree (atPos 1)=[some .declinedOwn,some .declinedOwn,some .declinedOwn] ∧
    atThree (atPos 2)=[none,none,none] ∧
    atThree (atPos 1 5 0)=[none,none,none] ∧
    atThree (atPos 1 4)=[none,none,none] ∧ atThree (atPos 1 6)=[none,none,none] ∧
    three (atPos 0)=[.ok [(1,1)],.ok [(1,1)],.ok [(1,1)]] ∧
    three (atPos 1)=[.error .refusedLimit,.error .refusedLimit,.error .refusedLimit] ∧
    three (atPos 2)=[.ok [(1,1)],.ok [(1,1)],.ok [(1,1)]] := by
  repeat' first | apply And.intro | rfl

theorem wholeOffered :
    atThree (atPos 0 10)=[some .declinedAll,none,none] ∧
    atThree (atPos 0 10 0)=[some .declinedAll,some .declinedAll,none] ∧
    atThree (atPos 1 10)=[some .declinedAll,some .declinedAll,some .declinedAll] ∧
    three (atPos 0 10 0)=[.error .refusedDebt,.error .refusedDebt,.ok [(1,1)]] := by
  repeat' first | apply And.intro | rfl

theorem separateInquiry :
    Decision problem .allRefusals .alsoLiability=.ok (some .declinedOwn) ∧
    Decision problem .atRefusal .alsoLiability=.ok (some .declinedOwn) ∧
    Decision problem .atRefusal .whole=.ok none ∧
    Decision repeated .atRefusal .whole=.error .repeatedId ∧
    Decision (requestAt 5 2 ⟨2,0⟩ ⟨2,1⟩ false false) .atRefusal .alsoLiability=.ok none ∧
    three problem=[.error .noCalculation,.error .noCalculation,.error .noCalculation] := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Collateral.Damage.Trial
