import Dogma.PledgeTenderLimit
set_option autoImplicit false
set_option maxHeartbeats 14200000
set_option maxRecDepth 14000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger.Defense.Tender.Limit
open Trial Reliance.Sample
def one (n : Nat) : Payments := ⟨[],[Ledger.Check.after n]⟩
def early := {Ledger.Check.after 1 with uid:=82,time:=⟨1,7⟩}
def two : Payments := ⟨[],[early,Ledger.Check.after 1]⟩
def test (i : Input) (e : Reliance.Expectation) (xs : Payments := one 2)
    (d : Condition := none) (r := Route.death heirs) (a := On.beforeOffer) :=
  review .start Lost.law i r .atRefusal a xs e d
def question (x n : Nat) (xs : Payments := one 2) := test (Check.caseAt n 6) (expected x) xs
def term (c : Bool) (v : Reliance.Term) :=
  let i := Check.caseAt 3 6
  test (if c then citizen i else i) (expected 2) two (sale v)

open Check (on_ off)
def bothAt (f g : Ruling) (e : Applied := .ordinary) := some (Reply.assessed e ⟨f,g⟩)
theorem smaller :
    question 2 3=bothAt (on_ 4) (off 3) ∧
    question 2 4=bothAt (off 4) (on_ 3) ∧
    question 2 2=bothAt (on_ 4) (on_ 3) ∧
    question 3 2=bothAt (on_ 4) (off 2) ∧
    question 0 5=bothAt (off 5) (off 5) ∧
    question 2 8=some (.whole .declinedAll) ∧
    question 2 4 (one 10)=some .paid ∧
    question 2 3 ⟨[],[]⟩=some .noInterveningPrice := by
  repeat' first | apply And.intro | rfl

theorem receipts :
    question 2 4 two=bothAt (off 4) (on_ 3) ∧
    question 2 3 two=question 2 3 ∧
    question 2 3 ⟨[],[{early with uid:=90},Ledger.Check.after 1]⟩=none ∧
    question 2 3 ⟨[],[Ledger.Check.after 1,early]⟩=none ∧
    test (Check.caseAt 3 6) (expected 2) two none (.company Company.Check.union)=bothAt (on_ 4) (off 3) ∧
    test (Check.caseAt 3 6) (expected 2) two none (.death heirs) .face=bothAt (on_ 4) (on_ 3) ∧
    test (Check.caseAt 3 6) {expected 2 with security:=18}=some .missing ∧
    test (Check.caseAt 3 6) {expected 2 with confirmed:=⟨4,2⟩}=some .missing := by
  repeat' first | apply And.intro | rfl

theorem conditions :
    term true .unchanged=bothAt (on_ 4) (off 3) .void ∧
    term false .unchanged=bothAt (on_ 5) (on_ 5) (.agreed .unchanged) ∧
    term false (.cap 1)=bothAt (on_ 4) (on_ 4) (.agreed (.cap 1)) ∧
    term false (.separate 77)=some (.determineTerm (.agreed (.separate 77))) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger.Defense.Tender.Limit
