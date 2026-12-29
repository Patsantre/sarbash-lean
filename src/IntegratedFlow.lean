import IntegratedCases
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000
namespace Revision.Integrated.Tests
open Life Life.Ledger Mixed

def sample : Report := (evaluate full strict).toOption.get (by rfl)
theorem reachable : evaluate full strict = .ok sample := rfl



theorem full_flow :
    sample.history.map Event.id = [1,2,3,4,5,6,7,8,9,10] ∧
    sample.answer.principal.book.ids = [1,2,3,4,5,6,7,8] ∧
    sample.answer.principal.book.offset = 2 ∧
    sample.answer.principal.book.remaining = 0 ∧
    sample.answer.principal.book.reimbursed 5 .credited = 1 ∧
    sample.answer.review 5 .suretyRight = .title ⟨5,.suretyRight,4,2,1,1⟩ .satisfied ∧
    sample.answer.review 7 .repeatRegress = .title ⟨7,.repeatRegress,4,2,2,2⟩ .satisfied ∧
    (sample.query 7).regress.effect .checkBalance .filing1239 = .accrued 2 1 2 ∧
    (sample.query 7).regress.effect .checkBalance .receipt1238 = .accrued 2 1 2 ∧
    (sample.query 7).balance.returned = 2 ∧
    (sample.query 7).balance.dueToDebtor = some 0 ∧
    run (full true) = .error (.history (.primary (.offset (.rejected 4 .statementLimit)))) := by
  repeat' first | apply And.intro | rfl

theorem sample_plan : ∃ π pick, PlanCheck.Compatible sample.answer π ∧
    PlanCheck.Across full.input sample.answer π ∧ Supports sample.answer pick :=
  (common_plan reachable).mp rfl

theorem sample_return :
    let r := {DerivedReturn.Tests.finish with order := 11}
    ∃ g rs, DerivedReturn.Posted full.input sample.ledger [] r g ∧
      rs.map FilingReview.Receipt.event = g.receipts ∧ FilingReview.totalPaid rs = g.face ∧
      sample.before 7 4 11 = some ⟨⟨7,7,2,1,g.face,rs⟩,0,g.face⟩ := by
  let r := {DerivedReturn.Tests.finish with order := 11}
  obtain ⟨g,rs,post,eq,amt,link,_⟩ :=
    before_payout (graph.mp reachable).1 (front := []) (r := r) (rest := []) rfl
  exact ⟨g,rs,post,eq,amt,link⟩

theorem no_second (r : DerivedReturn.Payout) (src : r.source = 7) (seen : r.day ≤ 4)
    (tail : List DerivedReturn.Payout) (p : Policy) (z : Report) :
    evaluate {full with payouts := full.payouts ++ r :: tail} p ≠ .ok z :=
  exhausted reachable (by rw [src]; rfl) seen tail p z

def openFile : Report := (evaluate incomplete).toOption.get (by rfl)
theorem no_plan :
    evaluate incomplete journal = .ok openFile ∧
    openFile.planIssues = [⟨8,5,.suretyRight,1,.unknown⟩] ∧
    openFile.offersOK = true ∧ openFile.filingsOK = true ∧
    (openFile.query 7).balance.returned = 2 ∧
    ¬(∃ π pick, PlanCheck.Compatible openFile.answer π ∧
        PlanCheck.Across incomplete.input openFile.answer π ∧ Supports openFile.answer pick) := by
  have ok : evaluate incomplete journal = .ok openFile := rfl
  exact ⟨ok,rfl,rfl,rfl,rfl,fun h => Bool.false_ne_true ((common_plan ok).mpr h)⟩



theorem independent :
    gates incomplete {plan := true} = .ok (false,false,true,true) ∧
    gates incomplete {proposals := true,balance := true} = .ok (true,false,true,true) ∧
    gates allFaults journal = .ok (true,false,false,false) ∧
    gates allFaults {plan := true} = .ok (false,false,false,false) ∧
    gates allFaults {proposals := true} = .ok (false,false,false,false) ∧
    gates allFaults {balance := true} = .ok (false,false,false,false) ∧
    gates allFaults strict = .ok (false,false,false,false) := by
  repeat' first | apply And.intro | rfl

theorem vova_flow :
    (evaluate (vova 2 true false) strict).map balanceV =
      .ok ([1,2,3,4,5,6],0,1,0,some 0,some 1,2,0,-2) ∧
    (evaluate vova strict).map balanceV =
      .ok ([1,2,3,4,5,6,7],0,1,1,some 0,some 0,1,0,-1) ∧
    run (vova 2 true true true) = .error (.history (.primary (.recovery 8 (.aboveLimit 0)))) ∧
    run (vova 2 true true false true) = .error (.history (.payment ⟨8,4,.aboveLimit 0⟩)) ∧
    run {vova with payouts := [{again with id := 6}]} =
      .error (.history (.format ⟨6,4,.duplicateId⟩)) ∧
    run {vova with payouts := [{again with order := 6}]} =
      .error (.history (.format ⟨7,4,.badOrder⟩)) ∧
    run (vova 1) = .error (.history (.primary (.recovery 6 (.ineligible .noExcess)))) ∧
    (evaluate (vova 1 false) strict).map balanceV =
      .ok ([1,2,3,4,5,7],0,0,1,some 0,some 0,1,0,-1) := by
  repeat' first | apply And.intro | rfl

end Revision.Integrated.Tests
