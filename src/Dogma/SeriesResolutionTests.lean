import Dogma.SeriesResolved
import Dogma.TrancheTrials
import Dogma.SeriesEveryTrials
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
namespace Dogma.Repeat.Slice.Resolution.Checks
open Life Life.Ledger Revision Integrated Comparison Common Common.Series Common.Series.Dates
open Pair.Trials Series.Tests Slice.Trial

inductive Test where
  | source | journal | series | table | funds | dates | route
  | accepted (count amount : Nat)
  deriving DecidableEq, Repr
def classify (q : Resolution.Request) :=
  match Public.singlePlan q with
  | .error .outsideCosts => Test.source
  | .error .journal => .journal
  | .error .series => .series
  | .error .noTable => .table
  | .error .noAllocation => .funds
  | .error (.evenings _) => .dates
  | .error .noCommon => .route
  | .ok u => .accepted u.schedules.length u.allocation.securedMoney

def plan (i : Integrated.Request) (f : Series.File) (channel : Option Path := none)
    (o := plain) (s := Selection.any) : Resolution.Request :=
  ⟨⟨i,f,[],1⟩,.costsOnly,o,s,channel⟩

def changed (d : Day) := history 1 [tick 4 (.paid 4 1 2 1),
  {tick 5 (.agreed .creditorAndIncoming false true) with day:=d}] []
def moved := history 1 [tick 4 (.agreed .creditorAndIncoming false false),tick 5 (.paid 4 1 2 1)] []
def check (i : Integrated.Request) (f : Series.File) :=
  match Public.slices i strict f plain with
  | .ok (.ok (d,o)) => some (d.readings.length,o.map Finding.verdict)
  | _ => none

theorem changeOfParty :
    check (changed 1) (agenda [4])=some (1,none) ∧
    check moved (agenda [5])=some (1,none) ∧
    check (changed 2) (agenda [4])=some (1,some .all) ∧
    classify (plan (changed 1) (agenda [4]))=.table ∧
    classify (plan moved (agenda [5]))=.table ∧
    classify (plan (changed 2) (agenda [4]))=.accepted 1 1 := by
  repeat' first | apply And.intro | rfl

theorem noEmpty :
    check twoCosts (agenda [4,5])=some (0,some .all) ∧
    classify (plan twoCosts (agenda [4,5]))=.dates ∧
    classify (plan twoCosts (agenda [4,5] .each))=.accepted 1 2 ∧
    classify (plan twoCosts (agenda [4,5] .each) (some .repeatRegress))=.route ∧
    classify (plan twoCosts (agenda [4,5] .each) (some .refund))=.route ∧
    classify (plan onePaid onlyOne)=.accepted 1 2 ∧
    classify (plan onePaid onlyOne (some .refund))=.route ∧
    classify (plan onePaid onlyOne (some .repeatRegress))=.route := by
  repeat' first | apply And.intro | rfl

theorem whichAllocation :
    classify (plan (data 2) (file [6]))=.accepted 1 2 ∧
    classify (plan (data 2) (file [6]) none plain .ordered)=.funds ∧
    classify (plan (data 2) (file [6]) none inverse .ordered)=.funds ∧
    classify (plan (data 2) (file [6]) none byMoney .ordered)=.accepted 1 2 ∧
    classify (plan (data 2) (file [6]) none plain (.specified 2 1))=.accepted 1 2 ∧
    classify (plan (data 2) (file [6]) none plain (.specified 1 1))=.funds ∧
    classify (plan (data 2) (file [6]) none plain (.specified 2 0))=.funds ∧
    classify (plan (data 2 true) (file [6]) none plain .ordered)=.accepted 1 2 := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.Slice.Resolution.Checks
