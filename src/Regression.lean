import FollowUp
import NoticeTests
set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 2000000

namespace Revision.Tests
open Life Life.Ledger Mixed

def file (info : Awareness) (refund : Option Bool := some true)
    (path : Option Path := none) (order := 4) : Evidence :=
  { facts := ⟨fun id => if id = 4 then some ⟨4,4,{refund := refund}⟩ else none,
        fun _ _ => some ⟨4,4,⟨some 4,some true⟩⟩⟩
    awareness := fun id => if id = 4 then some ⟨4,order,info⟩ else none
    select := fun id pool => if id == 4 && pool == .excess then path else none }

def unaware : Awareness := ⟨some false, some false⟩
def fixture (n := 1) : Input :=
  ⟨Compare.D.pairZ n n n n, file unaware, {}⟩

def both (i : Input) := (evaluate i).map (fun a => a.remedies 4)
def toK (n paid : Nat) : Claim := ⟨4,.refund,4,1,n,paid⟩
def toD (n paid : Nat) : Claim := ⟨4,.repeatRegress,4,2,n,paid⟩

theorem before_after :
    ((Life.Model.evaluate (fixture 1).story).map fun a => a.review 4 .repeatRegress)
      = .ok (.error .outsideScope) ∧
    both (fixture 1) = .ok (.alternative (toK 1 0), .alternative (toD 1 0)) := ⟨rfl,rfl⟩

def withFile (d : Evidence) : Input := {fixture 1 with evidence := d}

theorem evidence_matters :
    ask (withFile (file {})) 4 .repeatRegress = .ok (.conditional (toD 1 0) .unknown) ∧
    ask (withFile (file ⟨some true, some false⟩)) 4 .repeatRegress =
        .ok (.conditional (toD 1 0) .excluded) ∧
    ask (withFile (file ⟨some false, some true⟩)) 4 .repeatRegress =
        .ok (.conditional (toD 1 0) .excluded) ∧
    ask (withFile (file unaware (order := 5))) 4 .repeatRegress =
        .ok (.conditional (toD 1 0) .unknown) ∧
    ask (withFile (file unaware none)) 4 .refund = .ok (.conditional (toK 1 0) .unknown) ∧
    ask (withFile (file unaware (some false))) 4 .refund =
        .ok (.conditional (toK 1 0) .excluded) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem choose_one :
    both (withFile (file unaware (path := some .refund))) =
       .ok (.title (toK 1 0) (.payable 1), .gap .incompatible) ∧
    both (withFile (file unaware (path := some .repeatRegress))) =
       .ok (.gap .incompatible, .title (toD 1 0) (.payable 1)) := ⟨rfl,rfl⟩

def pay (i : Input) (id payer n : Nat) (route : Path) (source := 4)
    (dest := 4) (who := 2) : Input :=
  let z := i.story
  {i with story :=
    {z with raw := {z.raw with asOf := id, events := z.raw.events ++
        [⟨id,7,id,id,.paid payer dest who n⟩]}
            through := some id
            rules := {z.rules with reimbursements := z.rules.reimbursements ++
              [⟨id,source,route⟩]}}}

def partialD := pay (fixture 2) 5 2 1 .repeatRegress
def partialK := pay (fixture 2) 5 1 1 .refund

theorem reimburse :
    both (pay (fixture 1) 5 2 1 .repeatRegress) =
       .ok (.gap .incompatible, .title (toD 1 1) .satisfied) ∧
    both (pay (fixture 1) 5 1 1 .refund) =
       .ok (.title (toK 1 1) .satisfied, .gap .incompatible) ∧
    both partialD = .ok (.gap .incompatible, .title (toD 2 1) (.payable 1)) ∧
    both (pay partialD 6 2 1 .repeatRegress) =
       .ok (.gap .incompatible, .title (toD 2 2) .satisfied) ∧
    both (pay partialK 6 1 1 .refund) =
       .ok (.title (toK 2 2) .satisfied, .gap .incompatible) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem refuse :
    both (pay partialK 6 2 1 .repeatRegress) = .error (.recovery 6 .incompatible) ∧
    both (pay partialD 6 1 1 .refund) = .error (.recovery 6 .incompatible) ∧
    both (pay partialD 6 2 2 .repeatRegress) = .error (.recovery 6 (.aboveLimit 1)) ∧
    both (pay partialD 6 2 0 .repeatRegress) = .error (.recovery 6 .zero) ∧
    both (pay partialK 6 3 1 .repeatRegress) = .error (.recovery 6 .wrongPersons) ∧
    both (pay partialK 6 1 1 .refund 55) = .error (.recovery 6 .noSource) ∧
    both (pay (withFile (file {})) 5 2 1 .repeatRegress) =
       .error (.recovery 5 (.condition .unknown)) ∧
    both (pay (withFile (file unaware (path := some .refund))) 5 2 1 .repeatRegress) =
       .error (.recovery 5 .incompatible) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def settleOffset (z : Life.Model.Input) (d : Notice.File) :=
  (evaluate {story := z, offsets := d}).map (fun a => a.principal.book.remaining)

open Notice.Tests in
theorem full_run :
    settleOffset twice reused = .error (.offset (.rejected 3 .statementLimit)) ∧
    settleOffset twice Notice.Tests.separate = .ok 0 ∧
    settleOffset once (dossier (statement 2) 2 true) = .error (.offset (.rejected 2 .shortfall)) ∧
    settleOffset twice (partialFile 3) = .ok 0 ∧
    settleOffset twice {} = .error (.offset (.missing 2 .reference)) ∧
    settleOffset once {reused with statements := fun _ => some {(statement 1) with valid := some false}} =
       .error (.offset (.rejected 2 .valid)) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def notified := file ⟨some true,some false⟩ (path := some .repeatRegress)
def badChoice := withFile (file unaware (path := some .suretyRight))

theorem proposal_is_not_payment :
    both (withFile notified) =
       .ok (.alternative (toK 1 0), .conditional (toD 1 0) .excluded) ∧
    both badChoice = .ok (.alternative (toK 1 0), .alternative (toD 1 0)) ∧
    (explain badChoice 4 .repeatRegress).map Explanation.problem = .ok (some .incompatible) ∧
    (explain (withFile notified) 4 .repeatRegress).map Explanation.problem =
       .ok (some (.condition .excluded)) ∧
    both (pay (withFile notified) 5 1 1 .refund) =
       .ok (.title (toK 1 1) .satisfied, .gap .incompatible) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩


theorem first_amount_error :
    both (pay (pay (fixture 1) 5 2 2 .repeatRegress) 6 2 0 .repeatRegress) =
      .error (.recovery 5 (.aboveLimit 1)) := rfl

def onDay (i : Input) (n : Day) : Input :=
  {i with story := {i.story with raw := {i.story.raw with asOf := n}}}

theorem chronology :
    both (onDay partialD 4) =
      .ok (.alternative (toK 2 0), .alternative (toD 2 0)) ∧
    both (pay (fixture 1) 4 2 1 .repeatRegress) = .error (.recovery 4 .duplicateId) ∧
    both (pay (fixture 1) 5 2 1 .repeatRegress (who := 3)) = .error (.recovery 5 .wrongPersons) ∧
    both (pay (fixture 1) 5 2 1 .repeatRegress (dest := 1)) = .error (.recovery 5 .wrongPersons) ∧
    both (pay (fixture 1) 5 1 1 .refund (dest := 3)) = .error (.recovery 5 .wrongPersons) ∧
    both (pay (fixture 1) 5 2 1 .repeatRegress 1) = .error (.recovery 5 .wrongMark) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def limits (n cap d p : Nat) : Input := {fixture 1 with story := Compare.D.pairZ n cap d p}
theorem limited_domain :
    ask (limits 2 1 2 2) 4 .repeatRegress = .ok (.gap .outsideScope) ∧
    ask (limits 2 2 1 2) 4 .repeatRegress = .ok (.gap .outsideScope) ∧
    ask (limits 2 2 1 1) 4 .repeatRegress = .ok (.gap .outsideScope) ∧
    ask (limits 2 2 1 1) 4 .suretyRight =
      .ok (.conditional ⟨4,.suretyRight,4,2,1,0⟩ .unknown) ∧
    ask (fixture 1) 99 .repeatRegress = .ok (.gap .noSource) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def chosen := withFile (file unaware (path := some .repeatRegress))
def filing : Filing := ⟨4,4,5,4,2,1⟩
def secondView (i : Input) (f : Option Filing) :=
  (evaluate i).map fun a => a.followUp 4 f

theorem later_right :
    secondView chosen none = .ok (.compare ⟨2,1,none,false,0⟩) ∧
    secondView chosen (some filing) = .ok (.compare ⟨2,1,some true,false,0⟩) ∧
    secondView chosen (some {filing with day := 5}) = .ok (.compare ⟨2,1,none,false,0⟩) ∧
    secondView chosen (some {filing with order := 4}) = .ok .invalidFiling ∧
    secondView chosen (some {filing with source := 3}) = .ok .invalidFiling ∧
    secondView (pay chosen 5 2 1 .repeatRegress) none = .ok (.compare ⟨2,1,some true,true,1⟩) ∧
    secondView partialK none = .ok (.unconfirmed (.gap .incompatible)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def maturity (term : Option (E.Dated E.Term)) :=
  let d := chosen.evidence
  withFile {d with facts := {d.facts with maturity := fun _ _ => term}}

theorem claim_is_not_enforceability :
    ask (maturity none) 4 .repeatRegress = .ok (.title (toD 1 0) .missingTerm) ∧
    ask (maturity (some ⟨4,4,⟨some 5,some true⟩⟩)) 4 .repeatRegress =
      .ok (.title (toD 1 0) (.early 5)) ∧
    ask (maturity (some ⟨4,4,⟨some 4,some false⟩⟩)) 4 .repeatRegress =
      .ok (.title (toD 1 0) .blocked) ∧
    ask (maturity (some ⟨4,4,⟨some 4,none⟩⟩)) 4 .repeatRegress =
      .ok (.title (toD 1 0) .unknownDefences) ∧
    ask (maturity (some ⟨5,1,⟨some 4,some true⟩⟩)) 4 .repeatRegress =
      .ok (.title (toD 1 0) .missingTerm) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Revision.Tests
