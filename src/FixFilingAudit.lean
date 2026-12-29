import FixFilingCases
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

namespace Revision.FilingReview.Tests
open Life Life.Ledger Mixed


theorem G03 :
    legacy (pair 1) 4 (some (file 1)) = .ok (.compare ⟨2,1,some true,false,0⟩) ∧
    effects (pair 1) 4 [file 1] =
      .ok (some .repeatRegress,some true,some true,0,.accrued 2 1 1,.pending) ∧
    effects (pair 1) 4 [] =
      .ok (some .repeatRegress,none,none,0,.noFilingEvidence,.pending) ∧
    effects (pair 1 none) 4 [file 1] =
      .ok (none,some true,some true,0,
        .unconfirmed (.alternative ⟨4,.repeatRegress,4,2,1,0⟩),
        .unconfirmed (.alternative ⟨4,.repeatRegress,4,2,1,0⟩)) ∧
    (run (pair 1) [file 1]).map (fun a =>
      (a.answer.principal.book.remaining,a.answer.review 4 .repeatRegress,a.money)) =
      .ok (0,.title ⟨4,.repeatRegress,4,2,1,0⟩ (.payable 1),[]) := by
  repeat' first | apply And.intro | rfl



theorem FF16 :
    legacy (posted 1 1) 4 none = .ok (.compare ⟨2,1,some true,true,1⟩) ∧
    effects (posted 1 1) 4 [] =
      .ok (some .repeatRegress,none,none,1,.noFilingEvidence,.accrued 2 1 1) ∧
    effects (receive (pair 1 none) 1) 4 [] =
      .ok (some .repeatRegress,none,none,1,.noFilingEvidence,.accrued 2 1 1) ∧
    (run (receive (pair 1 none) 1) []).map (fun a =>
       ((a.report 4).regress.proposed,(a.report 4).confirmedOffer,
          (a.report 4).regress.chosen,a.check .checkBalance)) =
      .ok (none,none,some .repeatRegress,.ok ()) := by
  repeat' first | apply And.intro | rfl


theorem G04 :
    legacy (pair 2) 4 (some (file 1)) = legacy (pair 2) 4 (some (file 2)) ∧
    inspected (pair 2) [file 1] = .ok [(file 1,0,some 2,none,none)] ∧
    inspected (pair 2) [file 2] = .ok [(file 2,0,some 2,none,none)] ∧
    effects (pair 2) 4 [file 1] =
      .ok (some .repeatRegress,some true,some true,0,.partialFiling,.pending) ∧
    effects (pair 2) 4 [file 2] =
      .ok (some .repeatRegress,some true,some true,0,.accrued 2 1 2,.pending) ∧
    effects (pair 2) 4 [file 1,file 1 6] =
      .ok (some .repeatRegress,some true,some true,0,.partialFiling,.pending) := by
  repeat' first | apply And.intro | rfl

theorem RV09_no_decoder :
    ¬ ∃ decode : Next → Nat, ∀ n, 1 ≤ n → n ≤ 2 →
      (legacy (pair 2) 4 (some (file n))).map decode = .ok n := by
  rintro ⟨decode,h⟩
  have one := h 1 (by decide) (by decide)
  have two := h 2 (by decide) (by decide)
  rw [G04.1] at one
  cases one.symm.trans two



theorem FF02 :
    legacy (posted 1 1) 4 (some (file 1 6)) = .ok (.compare ⟨2,1,some true,true,1⟩) ∧
    inspected (posted 1 1) [file 1 6] =
      .ok [(file 1 6,1,some 0,none,some (.aboveBalance 0))] ∧
    effects (posted 1 1) 4 [file 1 6] =
      .ok (some .repeatRegress,some true,some false,1,.invalidDocuments,.accrued 2 1 1) ∧
    effects (posted 1 1) 4 [file 1 6] .journal =
      .ok (some .repeatRegress,some true,some true,1,.accrued 2 1 1,.accrued 2 1 1) ∧
    (run (posted 1 1) [file 1 6]).map (fun a => (a.check .journal,
       (a.check .checkBalance).toOption,a.answer.principal.book.remaining,
       (a.answer.accounts 4).paid)) =
      .ok (.ok (),none,0,1) := by
  repeat' first | apply And.intro | rfl



theorem G14 :
    legacy (posted 2 1) 4 none = .ok (.compare ⟨2,1,some true,true,1⟩) ∧
    amounts (receive (pair 2) 1 6) 4 [file 2] =
      .ok (1,1,0,.title ⟨4,.repeatRegress,4,2,2,1⟩ (.payable 1),
        .accrued 2 1 2,.partialReceipt 1 2,.accrued 2 1 1,.pending,.accrued 2 1 2) ∧
    amounts (posted 2 1) 4 [] =
      .ok (1,1,0,.title ⟨4,.repeatRegress,4,2,2,1⟩ (.payable 1),
        .noFilingEvidence,.partialReceipt 1 2,.accrued 2 1 1,.pending,.accrued 2 1 2) ∧
    amounts (single 8) 6 [post 2] =
      .ok (1,1,0,.title ⟨6,.repeatRegress,4,2,2,1⟩ (.payable 1),
        .accrued 2 1 2,.partialReceipt 1 2,.accrued 2 1 1,.pending,.accrued 2 1 2) := by
  repeat' first | apply And.intro | rfl


theorem old_tapes :
    effects twin 6 [post 1] =
      .ok (none,some true,some true,0,
        .unconfirmed (.alternative ⟨6,.repeatRegress,4,2,1,0⟩),
        .unconfirmed (.alternative ⟨6,.repeatRegress,4,2,1,0⟩)) ∧
    effects single 6 [] =
      .ok (some .repeatRegress,none,none,0,.noFilingEvidence,.pending) ∧
    inspected single [post 1] = .ok [(post 1,0,some 2,none,none)] ∧
    inspected single [post 2] = .ok [(post 2,0,some 2,none,none)] ∧
    inspected (single 8) [post 2] = .ok [(post 2,0,some 2,none,none)] ∧
    effects (single 8) 6 [] =
      .ok (some .repeatRegress,none,none,1,.noFilingEvidence,.partialReceipt 1 2) ∧
    inspected (single 10) [post 2 10] =
      .ok [(post 2 10,2,some 0,none,some (.aboveBalance 0))] := by
  repeat' first | apply And.intro | rfl

theorem RV09_bad :
    errors (single 8) [post 0] = .ok [(post 0,some .zero)] ∧
    errors (single 8) [{post 1 with day:=6,order:=1}] =
      .ok [({post 1 with day:=6,order:=1},some .badOrder)] ∧
    inspected single [post 1 8] = .ok [] ∧
    errors (single 8) [{post 1 with byWhom:=2}] =
      .ok [({post 1 with byWhom:=2},some .wrongHolder)] ∧
    errors (single 8) [{post 1 with source:=7}] =
      .ok [({post 1 with source:=7},some .noSource)] ∧
    errors (single 8) [post 3] = .ok [(post 3,some (.aboveLimit 2))] := by
  repeat' first | apply And.intro | rfl

end Revision.FilingReview.Tests
