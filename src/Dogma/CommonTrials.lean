import Dogma.JoinedPublic

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
namespace Dogma.Repeat.Common.Tests
open Life Life.Ledger Mixed Revision Integrated Integrated.Tests Comparison Dogma.Pilot

def showCase (i : Integrated.Request) (s : Supplement) (q : Plan)
    (v : Policy := strict) : Option Result :=
  (Public.evaluate (.common i v s q) : Except Integrated.Error (Except Problem Result)).toOption.bind
    Except.toOption

def answers (i : Integrated.Request) (s : Supplement) (r : Repeat.Reading)
    (a : FilingReview.Reading := .receipt1238) (e : ElectionRule := .recorded)
    (v : Policy := strict) :=
  (showCase i s ⟨r,e,a⟩ v).map fun z => z.answers.map Row.result

def mailing : Repeat.Reading := ⟨.dispatch,.literal⟩
def noOffer := request (pair "B1239d" 2 0 (some (file 2)) none)
def previous (s : Supplement) (r : Repeat.Reading) :=
  (showCase (two 2) s ⟨r,.recorded,.receipt1238⟩).map fun z =>
    (z.comparison.atReceipt,z.history.actual.paid,z.history.cash,z.answers.map Row.result)

theorem corrected :
    previous quiet context = some (.accrued 2 1 2,2,⟨0,2⟩,[.due 2 1 2 2]) ∧
    previous mailed mailing = some (.accrued 2 1 2,2,⟨0,2⟩,[.incompatible]) ∧
    previous {quiet with avertible:=.no} cause =
      some (.accrued 2 1 2,2,⟨0,2⟩,[.incompatible]) ∧
    previous delivered context = some (.accrued 2 1 2,2,⟨0,2⟩,[]) ∧
    answers (two 2) {quiet with noDemand:=true} context = some [] ∧
    answers (two 2) {quiet with avertible:=.unknown} cause =
      some [.incompatible,.due 2 1 2 2] := by
  repeat' first | apply And.intro | rfl

theorem turn :
    answers (two 0) quiet context .filing1239 = some [.due 2 1 2 2] ∧
    answers (two 0) quiet context = some [.pending] ∧
    answers (two 1) quiet context .filing1239 = some [.due 2 1 2 2] ∧
    answers (two 1) quiet context = some [.partialReceipt 1 2] ∧
    answers (two 1) quiet context .proportional = some [.due 2 1 1 1] ∧
    answers (two 1) quiet context .firstReceipt = some [.due 2 1 2 2] ∧
    answers (two 1) quiet context .fullReceipt = some [.pending] ∧
    answers (two 2) quiet context = some [.due 2 1 2 2] ∧
    answers (attempt 2 1) quiet context = some [.due 2 1 2 1] ∧
    answers (attempt 2 2) quiet context = some [.due 2 1 2 0] ∧
    answers (attempt 2 3) quiet context = none := by
  repeat' first | apply And.intro | rfl

theorem separateSources :
    answers (oneGround true) quiet context = some [.due 2 1 1 1] ∧
    answers (oneGround false) quiet context = some [.due 2 1 1 0] ∧
    answers (vova 2 true true true) quiet context = none ∧
    answers (vova 2 true true false true) quiet context = none ∧
    answers direct quiet context = some [.refund] ∧
    answers (oneGround true) {quiet with noDemand:=true} context .filing1239 =
      some [.noAct] ∧
    answers (oneGround true) quiet context .filing1239 = some [.unproved] ∧
    answers (oneGround false) quiet context .filing1239 = some [.incompatible] := by
  repeat' first | apply And.intro | rfl

theorem paper :
    (showCase noOffer quiet ⟨context,.fullDocument,.filing1239⟩).map (fun z =>
      (z.history.recorded,z.history.actual.proposed,z.comparison.anyValidForm)) =
      some (none,[],some true) ∧
    answers noOffer quiet context .filing1239 = some [.unchosen] ∧
    answers noOffer quiet context .filing1239 .fullDocument = some [.due 2 1 2 2] ∧
    answers (moved 5) quiet context .filing1239 = some [.due 2 1 2 2] ∧
    answers (moved 6) quiet context .filing1239 = none ∧
    answers (moved 7) quiet context .filing1239 = none ∧
    answers (moved 7) quiet context .filing1239 .recorded journal = some [.invalidForm] ∧
    answers (moved 7) quiet context .receipt1238 .recorded journal = some [.partialReceipt 1 2] := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.Common.Tests
