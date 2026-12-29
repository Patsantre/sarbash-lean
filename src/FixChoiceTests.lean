import FixChoice
import Regression



set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
namespace Revision.ProposalCheck.Tests
open Life Life.Ledger Mixed

def rules : Model.Rules :=
  { release := .establishedUnlessDeclined, afterRefusal := .residual,
    wording := .contextual, priority := .unresolved, contractualConsent := true,
    reading := Surety.contextual, funds := .ownExpense, offsetBy := .counterparty }

def tick (j : Nat) (f : Fact) : Event := ⟨j,17,1,j,f⟩
def pay (j fromPerson toPerson n : Nat) := tick j (.paid fromPerson toPerson 2 n)
def sec (n : Nat) := tick 2 (.security 2 n false)
def doc (g : E.Grounds) : E.Facts :=
  ⟨fun _ => some ⟨1,0,g⟩, fun _ _ => some ⟨1,80,⟨some 1,some true⟩⟩⟩
def oneDay (n : Nat) (xs : List Event) (ms : List Model.Recourse) (g : E.Grounds)
    (os : List Offer) : Request :=
  { story := ⟨⟨⟨17,1,2,3,4,n,true⟩,1,tick 1 .opened :: xs⟩,some 1,
      {rules with reimbursements := ms}⟩
    facts := doc g
    awareness := fun _ => some ⟨1,0,⟨some false,some false⟩⟩
    offers := os }

def issues (s : Request) := (journal s).map fun j => j.report.map Row.problems
def verdict (s : Request) := match strict s with
  | .ok _ => true
  | .error _ => false

def bad : Offer := ⟨4,.excess,.suretyRight⟩
def reg : Offer := ⟨4,.excess,.repeatRegress⟩
def refund : Offer := ⟨4,.excess,.refund⟩
def ff01 := oneDay 1 [sec 1,pay 3 2 1 1,pay 4 4 1 1,pay 5 2 4 1]
  [⟨5,4,.repeatRegress⟩] {refund := some true} [bad]



theorem ff01_checked :
    (journal ff01).map (fun j =>
      let x := j.answer.explain 4 .repeatRegress
      (j.answer.principal.book.remaining,x.proposed,x.problem,x.chosen,
        x.finding,j.report.map fun r => (r.offer,r.observed.paid,r.observed.payments))) =
      .ok (0,some .suretyRight,some .incompatible,some .repeatRegress,
        .title ⟨4,.repeatRegress,4,2,1,1⟩ .satisfied,[(bad,1,[⟨5,4,.repeatRegress⟩])]) ∧
    issues ff01 = .ok [[.incompatible,.paymentMismatch ⟨5,4,.repeatRegress⟩]] ∧
    verdict ff01 = false ∧
    verdict {ff01 with offers := [reg]} = true ∧
    verdict {ff01 with offers := []} = true ∧
    (strict {ff01 with offers := []}).map (fun a => a.choice 4) = .ok (some .repeatRegress) ∧
    (strict {ff01 with offers := [refund]}).map (fun a => a.choice 4) =
      .error (.initial (.recovery 5 .incompatible)) := by
  repeat' first | apply And.intro | rfl



def twins := {ff01 with offers := [reg,reg]}
def conflict := {ff01 with offers := [refund,reg]}
def both := {ff01 with offers := [reg,refund,reg]}

theorem collisions_checked :
    issues twins = .ok [[.duplicate],[.duplicate]] ∧ verdict twins = false ∧
    issues conflict = .ok [[.conflict,.paymentMismatch ⟨5,4,.repeatRegress⟩],[.conflict]] ∧
    verdict conflict = false ∧ verdict {conflict with offers := [reg,refund]} = false ∧
    issues both = .ok [[.duplicate,.conflict],[.conflict,.paymentMismatch ⟨5,4,.repeatRegress⟩],
      [.duplicate,.conflict]] ∧
    (journal both).map (fun j => (j.report.map Row.offer,j.answer.evidence.select 4 .excess,
      j.answer.choice 4)) = .ok ([reg,refund,reg],none,some .repeatRegress) := by
  repeat' first | apply And.intro | rfl

def openPair := oneDay 1 [sec 1,pay 3 2 1 1,pay 4 4 1 1] [] {refund := some true} [reg]
def late := {openPair with awareness := fun _ => some ⟨1,5,⟨some false,some false⟩⟩}
def notified := {openPair with awareness := fun _ => some ⟨1,4,⟨some true,some false⟩⟩}
def unlisted := {openPair with offers :=
  [reg,⟨99999,.excess,.refund⟩,⟨99999,.credited,.suretyRight⟩,⟨2,.excess,.refund⟩]}
def wrongId := {ff01 with offers := [⟨3,.excess,.repeatRegress⟩]}
def wrongPool := {ff01 with offers := [⟨4,.credited,.repeatRegress⟩]}

theorem support_and_keys :
    issues late = .ok [[.condition .unknown]] ∧
    issues notified = .ok [[.condition .excluded]] ∧
    issues unlisted = .ok [[],[.noSource],[.noSource],[.ineligible .noExpense]] ∧
    verdict unlisted = false ∧
    issues wrongId = .ok [[.ineligible .outsideScope]] ∧
    issues wrongPool = .ok [[.incompatible]] ∧
    issues {ff01 with offers := [⟨5,.excess,.refund⟩]} = .ok [[.noSource]] ∧
    (journal wrongPool).map (fun j => (j.answer.evidence.select 4 .credited,
      j.answer.evidence.select 4 .excess,j.answer.choice 4)) =
        .ok (some .repeatRegress,none,some .repeatRegress) := by
  repeat' first | apply And.intro | rfl


def dual := oneDay 4 [sec 4,pay 3 4 1 6,pay 4 2 4 2,pay 5 1 4 1,pay 6 2 4 2]
  [⟨4,3,.suretyRight⟩,⟨5,3,.refund⟩,⟨6,3,.suretyRight⟩]
  {surety := some true,refund := some true} [⟨3,.credited,.suretyRight⟩,⟨3,.excess,.refund⟩]

def short (r : Row) :=
  (r.offer,r.observed.payments.map Model.Recourse.payment,r.observed.paid,r.problems)

theorem kept_pools :
    verdict dual = true ∧
    (journal dual).map (fun j => j.report.map short) =
      .ok [(⟨3,.credited,.suretyRight⟩,[4,6],4,[]),(⟨3,.excess,.refund⟩,[5],1,[])] ∧
    (strict dual).map (fun a => (a.review 3 .suretyRight,a.review 3 .refund)) =
      .ok (.title ⟨3,.suretyRight,4,2,4,4⟩ .satisfied,
        .title ⟨3,.refund,4,1,2,1⟩ (.payable 1)) ∧
    issues {dual with offers := [⟨3,.credited,.refund⟩,⟨3,.excess,.suretyRight⟩]} =
      .ok [[.incompatible,.paymentMismatch ⟨4,3,.suretyRight⟩,.paymentMismatch ⟨6,3,.suretyRight⟩],
           [.incompatible,.paymentMismatch ⟨5,3,.refund⟩]] := by
  repeat' first | apply And.intro | rfl



def credit (w : Option Bool) (os : List Offer := []) :=
  oneDay 1 [sec 1,pay 3 4 1 1,pay 4 2 4 1] [⟨4,3,.suretyRight⟩] {surety := w} os
def offer3 : List Offer := [⟨3,.credited,.suretyRight⟩]

theorem credit_independent :
    verdict (credit none) = true ∧ verdict (credit (some false)) = true ∧
    (strict (credit none)).map (fun a => a.review 3 .suretyRight) =
      .ok (.conditional ⟨3,.suretyRight,4,2,1,1⟩ .unknown) ∧
    issues (credit none offer3) = .ok [[.condition .unknown]] ∧
    issues (credit (some false) offer3) = .ok [[.condition .excluded]] ∧
    verdict (credit (some true) offer3) = true ∧
    (strict (credit (some true) offer3)).map (fun a => a.review 3 .suretyRight) =
      .ok (.title ⟨3,.suretyRight,4,2,1,1⟩ .satisfied) := by
  repeat' first | apply And.intro | rfl



def creditConflict := oneDay 4
  [tick 2 (.agreed .creditorAndIncoming false false),pay 3 3 1 4,pay 4 2 3 1]
  [⟨4,3,.equalPair⟩] {shares := .equal,transfer := .forD 4 false}
  [⟨3,.credited,.incomingRight 4 false⟩]

theorem credit_mismatch :
    issues creditConflict = .ok [[.ineligible .incompatible,.paymentMismatch ⟨4,3,.equalPair⟩]] ∧
    verdict creditConflict = false ∧
    verdict {creditConflict with offers := [⟨3,.credited,.equalPair⟩]} = true := by
  repeat' first | apply And.intro | rfl


def dated (n : Nat) (f : Fact) : Event := ⟨n,51,n,1,f⟩
def letters : Notice.File :=
  let act := fun n => B.Statement.mk 73 2 1 (some ⟨n,2⟩) ⟨n,2⟩
    (some true) (some true) (some true) (some true) (some true)
  { titles := fun j => if j = 73 then some ⟨2,2,⟨2,0⟩⟩ else none
    statements := fun j => if j = 83 then some (act 3) else if j = 84 then some (act 4) else none
    ref := fun j => if j = 3 ∨ j = 4 then some (80+j) else none }

def datedTape (n : Nat) (xs : List Event) (ms : List Model.Recourse)
    (f : Notice.File) (os : List Offer) : Request :=
  { story := ⟨⟨⟨51,1,2,3,4,n,true⟩,10,dated 1 .opened :: xs⟩,some 10,
      {rules with reimbursements := ms}⟩
    facts := ⟨fun j => some ⟨j,1,{refund := some true}⟩,fun j _ => some ⟨j,1,⟨some j,some true⟩⟩⟩
    awareness := fun j => some ⟨j,1,⟨some false,some false⟩⟩
    offsets := f, offers := os }

def r02 := datedTape 4 [dated 2 (.security 2 2 false), dated 3 (.offsetApplied 2 1),
    dated 4 (.offsetApplied 2 1),dated 5 (.paid 2 1 2 2),dated 6 (.paid 4 1 2 1),
    dated 7 (.paid 4 1 2 1),dated 8 (.paid 2 4 2 1),dated 9 (.paid 1 4 2 1)]
    [⟨8,6,.repeatRegress⟩,⟨9,7,.refund⟩] letters [⟨6,.excess,.suretyRight⟩]

def p03 := datedTape 1 [dated 2 (.security 2 1 false),dated 5 (.paid 2 1 2 1),
    dated 6 (.paid 4 1 2 1)] [] {} []
def reg6 : Offer := ⟨6,.excess,.repeatRegress⟩
def refund7 : Offer := ⟨7,.excess,.refund⟩
def goodTwo := {r02 with offers := [reg6,refund7]}
def mixed := {r02 with offers := [refund7,⟨6,.excess,.suretyRight⟩]}
def swapped := {r02 with offers := [⟨7,.excess,.repeatRegress⟩,⟨6,.excess,.refund⟩]}

theorem two_sources :
    (journal r02).map (fun j => (j.answer.principal.book.remaining,j.answer.principal.book.offset,
      j.answer.choice 6,j.answer.choice 7,j.answer.receipts)) =
      .ok (0,2,some .repeatRegress,some .refund,[⟨8,6,.repeatRegress⟩,⟨9,7,.refund⟩]) ∧
    issues r02 = .ok [[.incompatible,.paymentMismatch ⟨8,6,.repeatRegress⟩]] ∧
    verdict r02 = false ∧
    issues mixed = .ok [[],[.incompatible,.paymentMismatch ⟨8,6,.repeatRegress⟩]] ∧
    verdict mixed = false ∧
    (journal goodTwo).map (fun j => j.report.map short) =
      .ok [(reg6,[8],1,[]),(refund7,[9],1,[])] ∧
    verdict goodTwo = true ∧ verdict {goodTwo with offers := [refund7,reg6]} = true ∧
    (strict swapped).map (fun a => a.choice 6) = .error (.initial (.recovery 8 .incompatible)) := by
  repeat' first | apply And.intro | rfl

theorem free_choice :
    verdict p03 = true ∧
    (strict p03).map (fun a => (a.choice 6,a.remedies 6)) =
      .ok (none,.alternative ⟨6,.refund,4,1,1,0⟩,.alternative ⟨6,.repeatRegress,4,2,1,0⟩) ∧
    missing p03 [(6,.excess)] = [(6,.excess)] ∧
    missing {p03 with offers := [reg6]} [(6,.excess)] = [] ∧
    missing ff01 [(4,.excess)] = [] ∧
    missing twins [(4,.excess)] = [(4,.excess)] ∧
    (strict {p03 with offers := [reg6]}).map (fun a => a.choice 6) = .ok (some .repeatRegress) ∧
    (strict {p03 with offers := [⟨6,.excess,.refund⟩]}).map (fun a => a.choice 6) = .ok (some .refund) := by
  repeat' first | apply And.intro | rfl


theorem old_complete : Encodes Revision.Tests.chosen [reg] := by
  intro j k
  change paths [reg] j k =
    (if j == 4 && k == Pool.excess then some Path.repeatRegress else none).toList
  by_cases h : j = 4
  · subst j; cases k <;> rfl
  · have t := Ne.symm h
    simp [paths,reg,t,h]

def migrated := restore Revision.Tests.chosen [reg] old_complete

theorem old_retained :
    migrated.input = Revision.Tests.chosen ∧ verdict migrated = true ∧
    (strict migrated).map (fun a => a.remedies 4) =
      .ok (.gap .incompatible,.title ⟨4,.repeatRegress,4,2,1,0⟩ (.payable 1)) :=
  ⟨(restored old_complete).1,rfl,rfl⟩



def hidden := {p03 with offers := [⟨10001,.credited,.suretyRight⟩]}
def oldScan (i : Input) := (evaluate i).map fun a => legacy a
def queried (i : Input) := (evaluate i).map fun a => match probe a (10001,.credited) with
  | .absent _ => none
  | .offered r => some r.problems

theorem old_limited :
    oldScan p03.input = oldScan hidden.input ∧ queried p03.input = .ok none ∧
    queried hidden.input = .ok (some [.noSource]) ∧
    verdict hidden = false ∧ verdict p03 = true ∧
    ¬ Encodes hidden.input [] := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro h
  have impossible : ([] : List Path) = [.suretyRight] := h 10001 .credited
  contradiction


theorem no_substitution :
    ¬ Encodes Revision.Tests.chosen [⟨3,.excess,.repeatRegress⟩] ∧
    ¬ Encodes Revision.Tests.chosen [⟨4,.credited,.repeatRegress⟩] ∧
    ¬ Encodes Revision.Tests.chosen [reg,reg] ∧
    ¬ Encodes Revision.Tests.chosen [refund] := by
  repeat' apply And.intro
  all_goals
    intro h
    have impossible := h 4 .excess
    contradiction

end Revision.ProposalCheck.Tests
