import Dogma.CessionPleaSource
import Dogma.CessionTermsAtTrials
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

namespace Dogma.Cession.TermsAt.PleaSource.Examples
open Trials (loan clearRules answer plea arose pay)
def alt : File := {loan with initial:={loan.initial with b:={loan.initial.b with source:=22}}}
def before := loan.initial.b
def now := {before with units:=60,creditor:=6}
def item : Entry := ⟨some before,now,plea⟩
def test (e : Entry) (f := loan) (v := Defence.Reading.basis) :=
  inspect f (Trials.book .digital) clearRules v e

theorem transfer :
    answer plea .basis loan=some true ∧ answer plea .basis alt=some true ∧
    test item=some .available ∧ test item alt=some .otherDebt ∧
    test {item with debt:=none}=some .unknownSource ∧
    test {item with debt:=some alt.initial.b} alt=some .otherDemand ∧
    test {item with debt:=some alt.initial.b,demand:={now with source:=22}} alt=some .available ∧
    test {item with debt:=some {before with object:=.money 2}}=some .otherDebt ∧
    test {item with debt:=some {before with basis:=.derived 7}}=some .otherDebt ∧
    test {item with debt:=some {before with deal:=18}}=some .otherDebt ∧
    test {item with debt:=some {before with creditor:=4}}=some .otherDebt ∧
    test {item with demand:={now with creditor:=3}}=some .otherDemand ∧
    test {item with demand:={now with units:=61}}=some .otherDemand ∧
    test item {loan with payments:=[pay 39]}=some .otherDemand ∧
    test {item with demand:={now with units:=61}} {loan with payments:=[pay 39]}=some .available := by
  repeat' first | apply And.intro | rfl

theorem objection :
    test {item with plea:=arose 1} loan .basis=some .available ∧
    test {item with plea:=arose 1} loan .held=some .outside ∧
    test {item with plea:=arose 2}=some .outside ∧
    test {item with plea:={plea with proved:=false}}=some .unproved ∧
    test {item with plea:={plea with learned:=⟨20,2⟩}}=some .unproved ∧
    test {item with plea:={plea with against:=6}}=some .outside ∧
    test {item with plea:={plea with key:=8}}=some .outside ∧
    test item {loan with complete:=false}=none ∧
    test item {loan with payments:=[pay 40 2]}=none := by
  repeat' first | apply And.intro | rfl
def delayed := {loan with box:=Mail.Trials.inbox [Mail.Trials.letter loan.move 3 8 3]}
theorem arrival :
    test {item with plea:=arose 2} loan .basis=some .outside ∧
    test {item with plea:=arose 2} delayed .basis=some .available ∧
    test {item with plea:=arose 2} delayed .held=some .available ∧
    test {item with plea:=arose 4} delayed .basis=some .outside := by
  exact ⟨rfl,rfl,rfl,rfl⟩
end Dogma.Cession.TermsAt.PleaSource.Examples
