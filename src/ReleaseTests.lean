import IntegratedReview
import IntegratedCriterion
import IntegratedTurnover
import IntegratedTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Revision.Integrated.Release
open Life Life.Ledger Mixed Comparison Tests

def supported (offers : List ProposalCheck.Offer) : Request :=
  let s := request (credit "" (some true))
  {s with base := {s.base with offers}}

def unpaid : Request :=
  let s := supported []
  let b := s.base.story
  {s with base := {s.base with story := {b with
    raw := {b.raw with events := b.raw.events.take 3}
    rules := {b.rules with reimbursements := []}}}}

def wrong := supported [⟨3,.credited,.equalPair⟩]

private theorem omitted {s : Request} {z : Report} (ok : evaluate s strict = .ok z)
    (empty : s.base.offers = [])
    (hit : z.routes 3 .credited = ⟨[],[⟨4,3,.suretyRight⟩],1⟩) :
    ¬ PlanCheck.Preserves z.answer := by
  rintro ⟨π,h,same⟩
  have m : (⟨4,3,.suretyRight⟩ : Model.Recourse) ∈ (z.routes 3 .credited).payments := by
    rw [hit]; exact List.mem_cons_self ..
  obtain ⟨_,_,l,mem,d,reason,flow,_⟩ := credited_path.mp m
  have paid : E.Paid z.answer.principal.book 3 .suretyRight := ⟨l,mem,d,reason,flow⟩
  have key := (same 3).symm.trans (h.paid _ _ paid)
  rw [(graph.mp ok).1.registry.2,empty] at key
  contradiction

private theorem output :
    (evaluate (supported []) strict).map (fun z =>
      (z.hasPlan,z.routes 3 .credited,z.answer.review 3 .suretyRight)) =
      .ok (true,⟨[],[⟨4,3,.suretyRight⟩],1⟩,
      .alternative ⟨3,.suretyRight,4,2,1,1⟩) := rfl



theorem free_paid :
    ∃ z, evaluate (supported []) strict = .ok z ∧ z.hasPlan = true ∧
      z.routes 3 .credited = ⟨[],[⟨4,3,.suretyRight⟩],1⟩ ∧
      z.answer.review 3 .suretyRight = .alternative ⟨3,.suretyRight,4,2,1,1⟩ ∧
      ¬ PlanCheck.Preserves z.answer := by
  have facts := output
  cases ok : evaluate (supported []) strict with
  | error e => rw [ok] at facts; cases facts
  | ok z =>
    rw [ok] at facts
    have a := Except.ok.inj facts
    obtain ⟨plan,hit,answer⟩ := (Prod.mk.inj a).imp_right Prod.mk.inj
    exact ⟨z,rfl,plan,hit,answer,omitted ok rfl hit⟩


theorem two_books :
    ∃ z w, evaluate (supported []) strict = .ok z ∧ evaluate unpaid strict = .ok w ∧
      z.answer.principal.book.reimbursed 3 .credited = 1 ∧
      w.answer.principal.book.reimbursed 3 .credited = 0 ∧
      z.answer.principal.book.remaining = w.answer.principal.book.remaining := by
  obtain ⟨z,h,_,routes,_⟩ := free_paid
  have out : (evaluate unpaid strict).map
      (fun w => w.answer.principal.book.reimbursed 3 .credited) = .ok 0 := rfl
  cases e : evaluate unpaid strict with
  | error err => rw [e] at out; cases out
  | ok w =>
    rw [e] at out
    exact ⟨z,w,h,rfl,congrArg Routes.paid routes,Except.ok.inj out,Turnover.same h e rfl rfl⟩


theorem paid_path :
    ∃ z, evaluate wrong strict = .error (.checks strict z) ∧
      evaluate wrong journal = .ok z ∧ z.hasPlan = true ∧
      z.routes 3 .credited = ⟨[.equalPair],[⟨4,3,.suretyRight⟩],1⟩ ∧
      z.offersOK = false := by
  let z := (evaluate wrong journal).toOption.get (by rfl)
  have e : evaluate wrong strict = .error (.checks strict z) := rfl
  exact ⟨z,e,(refused_journal e).2.1,rfl,rfl,rfl⟩

def withK := request (pair "" 1 0 (some (file 1)) (some .refund))
def hidden : Request := {both with documents := both.documents ++ [⟨110,{file 1 with day := 5}⟩]}
def tomorrow : Request :=
  let b := hidden.base.story
  {hidden with base := {hidden.base with story :=
    {b with raw := {b.raw with asOf := 5}, through := some 5}}}



theorem form_limits :
    (evaluate withK strict).map (fun z => z.filingStatus 4) =
      .ok ⟨some true,[(110,none)],.unconfirmed (.gap .incompatible),
        .unconfirmed (.gap .incompatible),none⟩ ∧
    (evaluate hidden strict).map (fun z => z.filingStatus 4) =
      .ok ⟨some true,[(110,none)],.accrued 2 1 1,.pending,none⟩ ∧
    (evaluate tomorrow journal).map (fun z => z.filingStatus 4) =
      .ok ⟨some false,[(110,some (.duplicateDocument 110)),(110,some (.duplicateDocument 110))],
        .invalidDocuments,.pending,none⟩ ∧
    gates tomorrow = .ok (false,true,true,false) ∧
    (evaluate tooLate journal).map (fun z => z.filingStatus 4) =
      .ok ⟨some false,[(110,some (.aboveBalance 0))],.invalidDocuments,.accrued 2 1 1,some 1⟩ := by
  repeat' first | apply And.intro | rfl



theorem complete :
    ∃ a rs, Criterion.Allow full strict a rs ∧ a.principal.book.offset = 2 ∧
      a.principal.book.reimbursed 5 .credited = 1 ∧ (a.accounts 7).paid = 2 ∧
      rs = [{DerivedReturn.Tests.finish with order := 11}] := by
  let z := (evaluate full strict).toOption.get (by rfl)
  exact ⟨z.answer,z.ledger.posted,(Criterion.issued ..).mp ⟨z,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

end Revision.Integrated.Release
