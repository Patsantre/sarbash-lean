import FixReturnInputs
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
namespace Revision.DerivedReturn.Tests
open Life Life.Ledger Mixed

def noMark : Revision.Error := .original (.chronology
  (.atEvent 4 (VChecks.e 6 4 (.paid 1 2 2 1)) (.wrongPerson .payer 1)))


theorem original_ff :
    legacy [4] = .error (.recovery 6 .wrongPersons) ∧
    legacy [5] = .error (.recovery 6 .noSource) ∧
    legacy [] = .error noMark ∧
    legacy [3] = .error (.recovery 6 (.ineligible .noExcess)) ∧
    ff16 = .ok (.compare ⟨2,1,some true,true,1⟩) ∧
    left (more [4]) [] = .error (.primary (.recovery 6 .wrongPersons)) ∧
    left (more [5]) [] = .error (.primary (.recovery 6 .noSource)) ∧
    left (more []) [] = .error (.primary noMark) ∧
    left (more [3]) [] = .error (.primary (.recovery 6 (.ineligible .noExcess))) ∧
    (DerivedReturn.evaluate unitRun []).map (fun z => z.primary.followUp 4) =
      .ok (.compare ⟨2,1,some true,true,1⟩) := by
  repeat' first | apply And.intro | rfl


theorem unit_success :
    view unitRun [] = .ok (0,[5],1,some 0,[],0,some 1) ∧
    view unitRun [back] = .ok (0,[5],1,some 0,[6],1,some 0) ∧
    view (posted 1 1 5 4 none) [back] = .ok (0,[5],1,some 0,[6],1,some 0) ∧
    (DerivedReturn.evaluate unitRun [back]).map (fun z =>
      (z.history,z.primary.principal.book.ids,z.primary.events.map Event.id,
        (z.balance 4).basis.toOption.map (fun g => (g.expense.id,g.closing.id)))) =
      .ok (unitRun.story.raw.events ++ [VChecks.e 6 4 (.paid 1 2 2 1)],[1,2,3,4],[1,2,3,4,5],
        some (4,5)) := by
  repeat' first | apply And.intro | rfl



theorem filing_boundary :
    (DerivedReturn.evaluate (pair 1) []).map (fun z =>
      (z.primary.followUp 4 (some filing),(z.balance 4).dueToDebtor)) =
      .ok (.compare ⟨2,1,some true,false,0⟩,none) ∧
    left (pair 1) [back] = .error (.payment ⟨6,4,.noReceipt⟩) ∧
    left (pair 1 none) [back] = .error (.payment ⟨6,4,.noReceipt⟩) ∧
    (DerivedReturn.evaluate sameDay [closeSameDay]).map (fun z =>
      (z.primary.followUp 4 (some filing),(z.balance 4).dueToSurety,(z.balance 4).dueToDebtor)) =
      .ok (.compare ⟨2,1,some true,true,1⟩,some 0,some 0) ∧
    (DerivedReturn.evaluate (posted 2 1 8) []).map (fun z =>
      (z.primary.followUp 4 (some {filing with amount := 2}),(z.balance 4).dueToSurety,
       (z.balance 4).dueToDebtor,(z.balance 4).basis)) =
      .ok (.compare ⟨2,1,some true,true,1⟩,some 1,none,.error (.incomplete 2 1)) ∧
    left (posted 2 1) [back] = .error (.payment ⟨6,4,.incomplete 2 1⟩) := by
  repeat' first | apply And.intro | rfl



theorem installments :
    left splitRun [back] = .error (.payment ⟨6,4,.incomplete 2 1⟩) ∧
    left splitRun [{part1 with settledBy := 5}] = .error (.payment ⟨6,4,.wrongReceipt⟩) ∧
    view splitRun [part1] = .ok (0,[5,8],2,some 0,[6],1,some 1) ∧
    view splitRun [part1,part2] = .ok (0,[5,8],2,some 0,[6,42],2,some 0) ∧
    left splitRun [part1,{part2 with amount := 2}] = .error (.payment ⟨42,4,.aboveLimit 1⟩) ∧
    left splitRun [part1,part2,{part2 with id := 43,order := 11}] =
      .error (.payment ⟨43,4,.aboveLimit 0⟩) := by
  repeat' first | apply And.intro | rfl

theorem resource :
    left unitRun [back,twice] = .error (.payment ⟨7,4,.aboveLimit 0⟩) ∧
    left unitRun [back,{twice with id := 6}] = .error (.format ⟨6,4,.duplicateId⟩) ∧
    left unitRun [{back with amount := 0}] = .error (.payment ⟨6,4,.zero⟩) ∧
    left unitRun [{back with amount := 2}] = .error (.payment ⟨6,4,.aboveLimit 1⟩) ∧
    left unitRun [{back with settledBy := 4}] = .error (.payment ⟨6,4,.wrongReceipt⟩) ∧
    left unitRun [{back with source := 3}] = .error (.payment ⟨6,3,.noRepeat⟩) ∧
    left unitRun [{back with source := 5}] = .error (.payment ⟨6,5,.noRepeat⟩) ∧
    left unitRun [{back with source := 99}] = .error (.payment ⟨6,99,.noRepeat⟩) ∧
    left toSurety [back] = .error (.payment ⟨6,4,.noReceipt⟩) ∧
    left (extend unitRun [] [⟨6,4,.refund⟩]) [back] = .error (.format ⟨6,4,.legacyMark⟩) := by
  repeat' first | apply And.intro | rfl

theorem roles :
    left unitRun [{back with debt := 77}] = .error (.format ⟨6,4,.wrongDebt⟩) ∧
    left unitRun [{back with payer := 4}] = .error (.format ⟨6,4,.wrongPersons⟩) ∧
    left unitRun [{back with payee := 4}] = .error (.format ⟨6,4,.wrongPersons⟩) ∧
    left unitRun [{back with payee := 99}] = .error (.format ⟨6,4,.wrongPersons⟩) ∧
    left unitRun [{back with payee := 3}] = .error (.payment ⟨6,4,.wrongPersons⟩) ∧
    left unresolved [toIncoming] =
      .error (.primary (.original (.money (.unknown 6 "обязанность лица 3 не установлена")))) ∧
    view incoming [toIncoming] 7 = .ok (0,[8],1,some 0,[9],1,some 0) ∧
    left incoming [{toIncoming with payee := 2}] = .error (.payment ⟨9,7,.wrongPersons⟩) := by
  repeat' first | apply And.intro | rfl

theorem chronology :
    left unitRun [{back with id := 1}] = .error (.format ⟨1,4,.duplicateId⟩) ∧
    left unitRun [{back with id := 5}] = .error (.format ⟨5,4,.duplicateId⟩) ∧
    left unitRun [{back with order := 4}] = .error (.format ⟨6,4,.badOrder⟩) ∧
    left unitRun [{back with order := 5}] = .error (.format ⟨6,4,.badOrder⟩) ∧
    left unitRun [back,{twice with order := 6}] = .error (.format ⟨7,4,.badOrder⟩) ∧
    left splitRun [part2,part1] = .error (.format ⟨6,4,.badOrder⟩) ∧
    left sameDay [back] = .error (.payment ⟨6,4,.noReceipt⟩) ∧
    left unitRun [{back with day := 3,order := 100}] = .error (.payment ⟨6,4,.noRepeat⟩) ∧
    left (throughDay (posted 1 1 5 5) 5) [back] = .error (.payment ⟨6,4,.noReceipt⟩) ∧
    left (posted 1 1 5 5) [back] = .error (.payment ⟨6,4,.noReceipt⟩) ∧
    view unitRun [tomorrow] = .ok (0,[5],1,some 0,[],0,some 1) ∧
    view (throughDay unitRun 5) [tomorrow] = .ok (0,[5],1,some 0,[6],1,some 0) := by
  repeat' first | apply And.intro | rfl


theorem tail :
    left unitRun [{tomorrow with amount := 0}] = .ok 0 ∧
    left (throughDay unitRun 5) [{tomorrow with amount := 0}] = .error (.payment ⟨6,4,.zero⟩) ∧
    left unitRun [{tomorrow with payer := 3}] = .error (.format ⟨6,4,.wrongPersons⟩) ∧
    left (posted 1 1 5 5) [{tomorrow with order := 5}] = .error (.format ⟨6,4,.badOrder⟩) ∧
    left (posted 1 1 5 5) [{back with id := 5}] = .error (.format ⟨5,4,.duplicateId⟩) := by
  repeat' first | apply And.intro | rfl



theorem two_sources :
    view twinInput [t1,t2] 4 = .ok (0,[7],1,some 0,[8],1,some 0) ∧
    view twinInput [t1,t2] 6 = .ok (0,[9],1,some 0,[10],1,some 0) ∧
    (DerivedReturn.evaluate twinInput [t1,t2]).map (fun z => z.history.map Event.id) =
      .ok [1,2,3,4,6,7,8,9,10] ∧
    left twinInput [t1,{t2 with source := 4}] = .error (.payment ⟨10,4,.wrongReceipt⟩) ∧
    left twinInput [t1,{t2 with source := 4,settledBy := 7}] =
      .error (.payment ⟨10,4,.aboveLimit 0⟩) ∧
    left twinInput [t1,{t2 with settledBy := 7}] = .error (.payment ⟨10,6,.wrongReceipt⟩) ∧
    left twinInput [{t1 with source := 6,settledBy := 9}] = .error (.payment ⟨8,6,.noReceipt⟩) ∧
    view mixedPaths [t1] 4 = .ok (0,[7],1,some 0,[8],1,some 0) ∧
    left mixedPaths [t1,t2] = .error (.payment ⟨10,6,.noReceipt⟩) := by
  repeat' first | apply And.intro | rfl

theorem retain_checks :
    left {unitRun with evidence := {}} [back] =
      .error (.primary (.recovery 5 (.condition .unknown))) ∧
    left {unitRun with evidence := {docs none with awareness := fun _ => some ⟨4,5,⟨some false,some false⟩⟩}} [back] =
      .error (.primary (.recovery 5 (.condition .unknown))) ∧
    left {unitRun with evidence := {docs none with awareness := fun _ => some ⟨4,4,⟨some true,some false⟩⟩}} [back] =
      .error (.primary (.recovery 5 (.condition .excluded))) ∧
    left (posted 1 1 5 4 (some .refund)) [back] =
      .error (.primary (.recovery 5 .incompatible)) ∧
    (DerivedReturn.evaluate (posted 1 1 5 4 (some .suretyRight)) [back]).map (fun z =>
      ((z.primary.explain 4 .repeatRegress).problem,(z.balance 4).dueToDebtor)) =
      .ok (some .incompatible,some 0) ∧
    combined false = .ok ([1,2,3,4,5,6,7,8,9,10],[1,2,3,4,5,6,7,8],5,2,0,
      .title ⟨5,.suretyRight,4,2,1,1⟩ .satisfied,
      .title ⟨7,.repeatRegress,4,2,2,2⟩ .satisfied,2,some 0) ∧
    combined true = .error (.primary (.offset (.rejected 4 .statementLimit))) := by
  repeat' first | apply And.intro | rfl


def sample : Report :=
  (DerivedReturn.evaluate (combination false) [finish]).toOption.get (by rfl)
theorem reachable : DerivedReturn.evaluate (combination false) [finish] = .ok sample := rfl
theorem sample_provenance : ∃ g, Posted (combination false) sample [] finish g :=
  provenance (rest := []) reachable rfl
theorem sample_final (r : Payout) (id : r.source = 7) (day : r.day ≤ 4)
    (ys : List Payout) (z : Report) :
    DerivedReturn.evaluate (combination false) ([finish] ++ r :: ys) ≠ .ok z :=
  no_more reachable (by rw [id]; rfl) day ys z

end Revision.DerivedReturn.Tests
