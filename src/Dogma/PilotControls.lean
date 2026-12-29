import Dogma.Pilot



set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 14000000
namespace Dogma.Pilot
open Life Life.Ledger Mixed Revision Revision.Integrated
open Revision.Integrated.Tests Revision.Comparison
open Dogma.Repeat

def direct := recorded DerivedReturn.Tests.toSurety
def terms (q : Request) :=
  (Integrated.evaluate q strict).toOption.map fun z =>
    (z.answer.remedies 4,z.routes 4 .excess)

theorem alternatives_and_actions :
    terms (personal none) = some ((.alternative ⟨4,.refund,4,1,1,0⟩,
      .alternative ⟨4,.repeatRegress,4,2,1,0⟩),⟨[],[],0⟩) ∧
    terms (personal (some .refund)) =
      some ((.title ⟨4,.refund,4,1,1,0⟩ (.payable 1),.gap .incompatible),⟨[.refund],[],0⟩) ∧
    terms (personal (some .repeatRegress)) =
      some ((.gap .incompatible,.title ⟨4,.repeatRegress,4,2,1,0⟩ (.payable 1)),⟨[.repeatRegress],[],0⟩) ∧
    terms direct = some ((.title ⟨4,.refund,4,1,1,1⟩ .satisfied,.gap .incompatible),
      ⟨[],[⟨5,4,.refund⟩],1⟩) ∧
    run (reroute .refund) = .error (.history (.primary (.recovery 6 .incompatible))) ∧
    run (reroute .repeatRegress) = .error (.history (.primary (.recovery 6 (.aboveLimit 0)))) := by
  repeat' first | apply And.intro | rfl


def oneGround (own : Bool) : Request :=
  if own then vova 2 true false
  else {vova 2 false false with payouts := [back]}

def readOwn (own : Bool) :=
  (Integrated.evaluate (oneGround own) strict).toOption.map fun z =>
    (z.history,(z.routes 3 .excess).paid,(z.query 4).balance.returned,
      (z.query 4).balance.dueToDebtor)

def paidOnce : List Event :=
  [⟨1,7,1,1,.opened⟩,⟨2,7,1,2,.security 2 1 false⟩,⟨3,7,3,3,.paid 2 1 2 2⟩,
   ⟨4,7,4,4,.paid 4 1 2 1⟩,⟨5,7,4,5,.paid 2 4 2 1⟩,⟨6,7,4,6,.paid 1 2 2 1⟩]

theorem two_sources :
    readOwn true = some (paidOnce,1,0,some 1) ∧
    readOwn false = some (paidOnce,0,1,some 0) ∧
    (Integrated.evaluate vova strict).toOption.map balanceV =
      some ([1,2,3,4,5,6,7],0,1,1,some 0,some 0,1,0,-1) ∧
    run (vova 2 true true true) = .error (.history (.primary (.recovery 8 (.aboveLimit 0)))) ∧
    run (vova 2 true true false true) = .error (.history (.payment ⟨8,4,.aboveLimit 0⟩)) := by
  repeat' first | apply And.intro | rfl

theorem public_nonfactorization :
    ¬ ∃ f : List Event → Option Money, ∀ (q : Request) (z : Report),
      Integrated.evaluate q strict = .ok z → f z.history = (z.query 4).balance.dueToDebtor := by
  rintro ⟨f,rule⟩
  let a := (Integrated.evaluate (oneGround true) strict).toOption.get (by rfl)
  let b := (Integrated.evaluate (oneGround false) strict).toOption.get (by rfl)
  have hx : f paidOnce = some 1 := rule (oneGround true) a rfl
  have hy : f paidOnce = some 0 := rule (oneGround false) b rfl
  cases hx.symm.trans hy

def repeated := {two 0 with documents := [⟨110,file 2⟩,⟨110,file 2 6⟩]}
def moved (pos : Nat) := {two 1 with documents := [⟨110,file 2 pos⟩]}

theorem time_and_identity :
    stmt (moved 5) = .ok [(110,0,some 2,none)] ∧
    stmt (moved 6) = .ok [(110,0,some 2,some (.simultaneousEvent 5))] ∧
    stmt (moved 7) = .ok [(110,1,some 1,some (.aboveBalance 1))] ∧
    stmt {two 2 with documents := [⟨110,file 1 7⟩]} =
      .ok [(110,2,some 0,some (.aboveBalance 0))] ∧
    stmt repeated = .ok [(110,0,some 2,some (.duplicateDocument 110)),
      (110,0,some 2,some (.duplicateDocument 110))] ∧
    gates repeated strict = .ok (false,true,true,false) ∧
    stmt {two 0 with documents := [⟨110,{file 2 with byWhom := 3}⟩]} =
      .ok [(110,0,some 2,some .wrongHolder)] ∧
    run {two 2 with payouts := [{back with order := 7, payee := 3}]} =
      .error (.history (.payment ⟨6,4,.wrongPersons⟩)) := by
  repeat' first | apply And.intro | rfl

def ghost := {ignorant with base := {ignorant.base with
  offers := [⟨99,.credited,.suretyRight⟩,⟨99,.excess,.refund⟩]}}
def opposed := Integrated.Request.mk ProposalCheck.Tests.conflict [] []
def unknownPaid := request (credit "unknown" none)

def rejected (q : Request) :=
  match Integrated.evaluate q strict with
  | .error (.checks _ z) => some (z.history.map Event.id, z.offers.map ProposalCheck.Row.problems)
  | _ => none

theorem proposals :
    rejected ghost = some ([1,2,3,4],[[.noSource],[.noSource]]) ∧
    rejected opposed = some ([1,2,3,4,5],[[.conflict,.paymentMismatch ⟨5,4,.repeatRegress⟩],[.conflict]]) ∧
    gates unknownPaid strict = .ok (false,false,false,true) ∧
    (Integrated.evaluate unknownPaid journal).toOption.map (fun z =>
       (z.history.map Event.id,(z.routes 3 .credited).paid,z.planIssues)) =
      some ([1,2,3,4],1,[⟨4,3,.suretyRight,1,.unknown⟩]) := by
  repeat' first | apply And.intro | rfl

def front (amount : Nat) (notified := false) : Request :=
  let t := pair "P112" 290 0 none none
  let i := request {t with story := Compare.D.pairZ 290 290 290 amount}
  {i with base := {i.base with
    awareness := fun _ => some ⟨4,4,⟨some notified,some false⟩⟩}}

def old112 (first second : Nat) (notified : Bool) :=
  if notified then 0 else min first (second - (290-first))

theorem P112_limits :
    old112 290 290 false = 290 ∧ old112 290 310 false = 290 ∧
    old112 290 290 true = 0 ∧
    alternatives (front 290) =
      .ok (.alternative ⟨4,.refund,4,1,290,0⟩,.alternative ⟨4,.repeatRegress,4,2,290,0⟩) ∧
    alternatives (front 290 true) =
      .ok (.alternative ⟨4,.refund,4,1,290,0⟩,.conditional ⟨4,.repeatRegress,4,2,290,0⟩ .excluded) ∧
    alternatives (front 310) =
      .ok (.alternative ⟨4,.refund,4,1,310,0⟩,.gap .outsideScope) := by
  repeat' first | apply And.intro | rfl

end Dogma.Pilot
