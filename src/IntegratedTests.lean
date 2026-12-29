import IntegratedCases
import FixChoiceTests
import FixPlanTests
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 5000000
namespace Revision.Integrated.Tests
open Life Life.Ledger Mixed Comparison

def planOnly : Policy := {plan := true}
def offersOnly : Policy := {proposals := true}
def balanceOnly : Policy := {balance := true}

def paidCredit (x : Option Bool) :=
  (evaluate (request (credit "G01" x))).map fun z =>
    (z.planIssues,z.answer.review 3 .suretyRight,z.answer.principal.book.reimbursed 3 .credited)



theorem g01 :
    (observe (PlanCheck.Tests.tiny none)).map Legacy.planIssues =
      .ok [⟨4,3,.suretyRight,1,.unknown⟩] ∧
    (observe (PlanCheck.Tests.tiny (some false))).map Legacy.planIssues =
      .ok [⟨4,3,.suretyRight,1,.excluded⟩] ∧
    (observe (PlanCheck.Tests.tiny (some true))).map Legacy.planIssues = .ok [] ∧
    paidCredit none = .ok ([⟨4,3,.suretyRight,1,.unknown⟩],
      .conditional ⟨3,.suretyRight,4,2,1,1⟩ .unknown,1) ∧
    paidCredit (some false) = .ok ([⟨4,3,.suretyRight,1,.excluded⟩],
      .conditional ⟨3,.suretyRight,4,2,1,1⟩ .excluded,1) ∧
    paidCredit (some true) = .ok ([],.title ⟨3,.suretyRight,4,2,1,1⟩ .satisfied,1) ∧
    gates (request (credit "" none)) planOnly = .ok (false,false,false,true) ∧
    gates (request (credit "" (some false))) planOnly = .ok (false,false,false,true) ∧
    gates (request (credit "" (some true))) = .ok (true,true,true,true) := by
  repeat' first | apply And.intro | rfl

theorem g05 :
    gates (request g05) journal = .ok (true,true,false,true) ∧
    gates (request g05) planOnly = .ok (true,true,false,true) ∧
    gates (request g05) offersOnly = .ok (false,true,false,true) ∧
    gates (request (g05 none)) = .ok (true,true,true,true) ∧
    gates (request (g05 (some .repeatRegress))) = .ok (true,true,true,true) ∧
    (evaluate (request g05)).map (fun z =>
       (z.answer.choice 4,z.offers.map ProposalCheck.Row.problems)) =
      .ok (some .repeatRegress,[[.incompatible,.paymentMismatch ⟨5,4,.repeatRegress⟩]]) ∧
    gates ⟨ProposalCheck.Tests.twins,[],[]⟩ = .ok (false,true,false,true) ∧
    gates ⟨ProposalCheck.Tests.conflict,[],[]⟩ = .ok (false,true,false,true) ∧
    gates ⟨ProposalCheck.Tests.unlisted,[],[]⟩ = .ok (false,true,false,true) := by
  repeat' first | apply And.intro | rfl

theorem g02 :
    run (request (more "" [4])) = .error (.history (.primary (.recovery 6 .wrongPersons))) ∧
    run (request (more "" [5])) = .error (.history (.primary (.recovery 6 .noSource))) ∧
    run (request (more "" [3])) = .error (.history (.primary (.recovery 6 (.ineligible .noExcess)))) ∧
    run (request (more "" [])) = .error (.history (.primary (.original
      (.chronology (.atEvent 4 ⟨6,7,4,6,.paid 1 2 2 1⟩ (.wrongPerson .payer 1)))))) ∧
    run closed = .ok 0 ∧ run afterFiling = .ok 0 ∧
    run {closed with payouts := [back,again]} = .error (.history (.payment ⟨7,4,.aboveLimit 0⟩)) ∧
    run {paidLater with payouts := [{back with order := 5}]} =
      .error (.history (.payment ⟨6,4,.noReceipt⟩)) ∧
    run {closed with payouts := [{back with amount := 2}]} =
      .error (.history (.payment ⟨6,4,.aboveLimit 1⟩)) ∧
    run {closed with payouts := [{back with settledBy := 3}]} =
      .error (.history (.payment ⟨6,4,.wrongReceipt⟩)) ∧
    run {closed with payouts := [{back with order := 5}]} =
      .error (.history (.format ⟨6,4,.badOrder⟩)) ∧
    run {closed with payouts := [{back with amount := 0}]} =
      .error (.history (.payment ⟨6,4,.zero⟩)) := by
  repeat' first | apply And.intro | rfl

def freeDoc := request (pair "" 1 0 (some (file 1)) none)
def both := request (pair "" 1 0 (some (file 1)))
def tooLate := request (pair "" 1 1 (some (file 1 6)))

theorem g03 :
    effects both = .ok (some .repeatRegress,some true,0,.accrued 2 1 1,.pending,none) ∧
    effects (request (pair "" 1)) =
      .ok (some .repeatRegress,none,0,.noFilingEvidence,.pending,none) ∧
    effects freeDoc = .ok (none,some true,0,
      .unconfirmed (.alternative ⟨4,.repeatRegress,4,2,1,0⟩),
      .unconfirmed (.alternative ⟨4,.repeatRegress,4,2,1,0⟩),none) ∧
    effects afterFiling =
      .ok (some .repeatRegress,some true,1,.accrued 2 1 1,.accrued 2 1 1,some 0) ∧
    effects closed = .ok (some .repeatRegress,none,1,.noFilingEvidence,.accrued 2 1 1,some 0) := by
  repeat' first | apply And.intro | rfl

def timeView (s : Request) (pos : Nat) :=
  (evaluate s).map fun z => (z.before 4 4 pos).map fun a =>
    (a.right.amount,a.right.proofRows.map (fun r => r.event.id),a.returned,a.remaining)

theorem g04 :
    effects (request (pair "" 2 0 (some (file 1)))) =
      .ok (some .repeatRegress,some true,0,.partialFiling,.pending,none) ∧
    effects (request (pair "" 2 0 (some (file 2)))) =
      .ok (some .repeatRegress,some true,0,.accrued 2 1 2,.pending,none) ∧
    stmt tooLate = .ok [(110,1,some 0,some (.aboveBalance 0))] ∧
    gates tooLate journal = .ok (true,true,true,false) ∧
    gates tooLate balanceOnly = .ok (false,true,true,false) ∧
    stmt part = .ok [(110,0,some 2,none)] ∧
    stmt {part with documents := [⟨110,file 2 7⟩]} =
      .ok [(110,1,some 1,some (.aboveBalance 1))] ∧
    timeView afterFiling 6 = .ok none ∧
    timeView afterFiling 7 = .ok (some (1,[5],0,1)) ∧
    timeView afterFiling 8 = .ok (some (1,[5],1,0)) := by
  repeat' first | apply And.intro | rfl

theorem document_guards :
    stmt {afterFiling with documents := [⟨101,file 1 7⟩]} =
      .ok [(101,1,some 0,some (.simultaneousEvent 6))] ∧
    stmt {afterFiling with documents := [⟨101,file 1 6⟩]} =
      .ok [(101,0,some 1,some (.simultaneousEvent 5))] ∧
    stmt {both with documents := [⟨101,file 1⟩,⟨101,file 1 6⟩]} =
      .ok [(101,0,some 1,some (.duplicateDocument 101)),
           (101,0,some 1,some (.duplicateDocument 101))] ∧
    stmt {both with documents := [⟨101,file 1⟩,⟨102,file 1⟩]} =
      .ok [(101,0,some 1,some .simultaneousFiling),(102,0,some 1,some .simultaneousFiling)] ∧
    stmt {both with documents := [⟨101,file 1⟩,⟨101,{file 1 with day := 5}⟩]} =
      .ok [(101,0,some 1,none)] ∧
    stmt {both with documents := [⟨101,{file 1 with byWhom := 2}⟩]} =
      .ok [(101,0,some 1,some .wrongHolder)] ∧
    stmt {both with documents := [⟨101,{file 1 with against := 3}⟩]} =
      .ok [(101,0,some 1,some .wrongDebtor)] ∧
    stmt (incoming 4 3) = .ok [(121,0,some 1,none)] ∧
    effects (incoming 4 3) 7 =
      .ok (some .repeatRegress,some true,1,.accrued 3 1 1,.accrued 3 1 1,some 0) ∧
    stmt (incoming 4 2) = .ok [(121,0,some 1,some .wrongDebtor)] ∧
    stmt (incoming 3 3) = .ok [(121,0,some 1,some .wrongHolder)] ∧
    run {incoming 4 3 with payouts := [{DerivedReturn.Tests.toIncoming with order := 11,payee := 2}]} =
      .error (.history (.payment ⟨9,7,.wrongPersons⟩)) := by
  repeat' first | apply And.intro | rfl

end Revision.Integrated.Tests
