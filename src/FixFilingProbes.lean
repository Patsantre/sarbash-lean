import FixFilingCases
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

namespace Revision.FilingReview.Tests
open Life Life.Ledger Mixed

def twoPaid := receive (receive (pair 2 none) 1 6) 1 9 4 25



theorem same_day_order :
    inspected (receive (pair 2) 1 6) [file 2,file 2 6,file 2 7,file 1 8] =
      .ok [(file 2,0,some 2,none,none),
        (file 2 6,0,some 2,some (.simultaneousEvent 5),some (.simultaneousEvent 5)),
        (file 2 7,1,some 1,none,some (.aboveBalance 1)),
        (file 1 8,1,some 1,none,none)] ∧
    inspected twoPaid [file 1 10,file 2 5,file 1 8] =
      .ok [(file 1 10,2,some 0,none,some (.aboveBalance 0)),
        (file 2 5,0,some 2,none,none),(file 1 8,1,some 1,none,none)] ∧
    (run twoPaid [file 2,file 1 8,file 1 10]).map
      (fun a => a.rows.map (fun r => r.previous.map (fun w => w.event.id))) =
      .ok [[],[5],[5,25]] ∧
    errors twoPaid [file 2,file 1 8,file 1 10] =
      .ok [(file 1 10,some (.aboveBalance 0))] := by
  repeat' first | apply And.intro | rfl



theorem duplicates :
    effects (pair 1) 4 [file 1,file 1 6] =
      .ok (some .repeatRegress,some true,some true,0,.accrued 2 1 1,.pending) ∧
    errors (pair 1) [file 1,file 1] =
      .ok [(file 1,some .simultaneousFiling),(file 1,some .simultaneousFiling)] ∧
    effects (pair 1) 4 [file 1,file 1] =
      .ok (some .repeatRegress,some true,some false,0,.invalidDocuments,.pending) ∧
    (run (pair 1) [file 1,file 1 6]).map (fun a =>
      (a.answer.accounts 4,a.answer.principal.book.cost 4 .excess,a.check .checkBalance)) =
      .ok ({},1,.ok ()) := by
  repeat' first | apply And.intro | rfl

theorem malformed :
    errors (pair 2 none) [{file 1 with against:=3},{file 2 6 with byWhom:=2},
      file 2 2,{file 1 8 with source:=3},{file 1 9 with source:=90},file 0 10,file 3 11] =
      .ok [({file 1 with against:=3},some .wrongDebtor),
        ({file 2 6 with byWhom:=2},some .wrongHolder),(file 2 2,some .badOrder),
        ({file 1 8 with source:=3},some (.ineligible .outsideScope)),
        ({file 1 9 with source:=90},some .noSource),
        (file 0 10,some .zero),(file 3 11,some (.aboveLimit 2))] ∧
    (run (pair 1) [{file 1 with source:=3}]).map
      (fun a => ((a.report 4).filed,(a.report 3).filed,(a.report 3).validFiling .journal)) =
      .ok (none,some true,some false) ∧
    (run (twin 10) [{post 1 8 with source:=7}]).map (fun a => a.decisions.map
      (fun d => (d.entry.filing.source,d.entry.problemFor 6 .checkBalance,d.controlled))) =
      .ok [(7,some .wrongSource,none)] ∧
    form {file 1 with source:=3} (.eligible (VChecks.e 4 4 (.paid 4 1 2 1))
      ⟨4,.repeatRegress,4,2,1,0⟩) = some .wrongSource := by
  repeat' first | apply And.intro | rfl

def info (aware : Awareness) :=
  let i := pair 1
  {i with evidence := {i.evidence with awareness:=fun _ => some ⟨4,4,aware⟩}}

def details (i : Input) :=
  (run i [file 1]).map fun a =>
    let v := a.report 4
    (v.regress.status,v.regress.proposed,v.confirmedOffer,v.regress.problem,
      v.regress.chosen,v.validFiling .checkBalance,v.received,v.effect .checkBalance .filing1239)

theorem unknown_excluded :
    details (info {}) = .ok (some .unknown,some .repeatRegress,none,some (.condition .unknown),
      none,some true,0,.unconfirmed (.conditional ⟨4,.repeatRegress,4,2,1,0⟩ .unknown)) ∧
    details (info ⟨some true,some false⟩) =
      .ok (some .excluded,some .repeatRegress,none,some (.condition .excluded),
        none,some true,0,.unconfirmed (.conditional ⟨4,.repeatRegress,4,2,1,0⟩ .excluded)) ∧
    details (pair 1 (some .refund)) =
      .ok (some .supported,some .refund,some .refund,none,some .refund,
        some true,0,.unconfirmed (.gap .incompatible)) ∧
    details (receive (pair 1 (some .suretyRight)) 1 6) =
      .ok (some .supported,some .suretyRight,none,some .incompatible,some .repeatRegress,
        some true,1,.accrued 2 1 1) := by
  repeat' first | apply And.intro | rfl



theorem separate_sources :
    inspected (twin 10) [post 1 8,{post 1 8 with order:=3,source:=7},
      {post 1 10 with source:=7}] =
      .ok [(post 1 8,1,some 0,none,some (.aboveBalance 0)),
        ({post 1 8 with order:=3,source:=7},0,some 1,none,none),
        ({post 1 10 with source:=7},1,some 0,none,some (.aboveBalance 0))] ∧
    effects (twin 10) 7 [{post 1 10 with source:=7}] =
      .ok (some .refund,some true,some false,0,.unconfirmed (.gap .incompatible),
        .unconfirmed (.gap .incompatible)) ∧
    link (twin 10) [] 6 8 2 = .ok (some (51,6,2,1,1,[8])) ∧
    link (twin 10) [] 7 10 2 = .ok none := by
  repeat' first | apply And.intro | rfl



theorem before_G02 :
    link (pair 1) [file 1] 4 4 6 = .ok none ∧
    link (posted 1 1) [] 4 4 5 = .ok none ∧
    link (posted 1 1) [] 4 4 6 = .ok (some (7,4,2,1,1,[5])) ∧
    link (posted 1 1) [] 4 5 6 = .ok none ∧
    link (posted 2 1) [file 2 6] 4 4 7 = .ok none ∧
    link twoPaid [file 2] 4 4 8 = .ok none ∧
    link twoPaid [file 2] 4 4 9 = .ok none ∧
    link twoPaid [file 2] 4 4 10 = .ok (some (7,4,2,1,2,[5,25])) ∧
    link twoPaid [] 4 4 10 = .ok (some (7,4,2,1,2,[5,25])) ∧
    link (receive (pair 1 none) 1 5 4 5 false) [] 4 4 6 = .ok none := by
  repeat' first | apply And.intro | rfl

def tomorrow (payer n : Nat) :=
  add (pair 2) [⟨5,7,5,1,.paid payer 4 2 n⟩] [⟨5,4,.repeatRegress⟩]



theorem future_cases :
    inspected (tomorrow 3 1) [file 2] = .error (.recovery 5 .wrongPersons) ∧
    inspected (tomorrow 2 0) [file 2,file 0 2 5] = .ok [(file 2,0,some 2,none,none)] ∧
    inspected (onDay (tomorrow 2 0) 5) [file 2] = .error (.recovery 5 .zero) ∧
    inspected (tomorrow 2 1) [file 2,file 2 2 5] = .ok [(file 2,0,some 2,none,none)] ∧
    inspected (onDay (tomorrow 2 1) 5) [file 2,file 2 2 5] =
      .ok [(file 2,0,some 2,none,none),(file 2 2 5,1,some 1,none,some (.aboveBalance 1))] ∧
    effects (tomorrow 2 1) 4 [file 0 2 5] =
      .ok (some .repeatRegress,none,none,0,.noFilingEvidence,.pending) := by
  repeat' first | apply And.intro | rfl

end Revision.FilingReview.Tests
