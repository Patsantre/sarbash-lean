import Dogma.RenewalPackage
import Dogma.RenewalStatementTests
import Dogma.RenewalSupplementTests
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
namespace Dogma.Renewal.Supplement.Version.Tests
open Rent (lease due paid)
open Security.Statement.Tests (history)
open Security.Tests (deed)
open Supplement.Tests (initial written elsewhere duplicate)
def p := lease 80000 true true
def correct := written p {initial with place:=6}
def paper : File :=
  ⟨history [paid],initial,(Security.file p []).item,true,[(deed,correct.record)]⟩
def moved := written p {initial with place:=7}
def outcome (f : Annex) (x := paper) := (report .strict f due x).map Prod.snd

theorem allSign :
    outcome correct=some .linked ∧
    outcome {correct with debtor:=(written p).record}=some .unchanged ∧
    outcome {correct with creditor:=(written p).record}=some .unchanged ∧
    outcome moved=some .released ∧
    outcome moved {paper with consents:=[(deed,moved.record)]}=some .linked ∧
    outcome correct {paper with history:=history []}=none ∧
    outcome correct {paper with prior:={initial with place:=7}}=none ∧
    outcome correct {paper with consents:=[({deed with limit:=49999},correct.record),(deed,moved.record)]}=some .released ∧
    outcome correct {paper with agreed:=false}=some .released := by
  repeat' first | apply And.intro | rfl

def places (r : Reading) (a : Fallback) :=
  (commands elsewhere (result r elsewhere Renewal.Trials.cut a)).map fun z => (z.1.b.key,z.2.place)
theorem updates :
    enforce duplicate .original=enforce duplicate .revised ∧
    places .broad .noOther=[(8,6)] ∧ places .strict .noOther=[(7,5)] ∧
    places .strict .amendment=[(7,6)] ∧ places .strict .inAddition=[(7,5),(8,6)] ∧
    places .broad .amendment=[(8,6)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Renewal.Supplement.Version.Tests
