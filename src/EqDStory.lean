import EqDPControls
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
open Obligations.DebtAssumption
open Obligations.Surety (Moment)
open Obligations.PluralObligation.Recourse (betweenTwo)
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000



def storyCut (day : Nat) : Moment := ⟨day,100⟩
def storyRow (e : Event) : Option Row :=
  match e.fact with
  | .paid 40 10 d _ => external (.priorSurety 2 d) e
  | .paid _ 10 _ _ => external .principal e
  | .paid 20 30 20 _ => internalRow e
  | _ => none
def storyFile (i : Input) : Dossier :=
  let xs := visible i.raw
  let signed := xs.find? (fun e => e.id == 3)
  let release := signed.any (fun e => e.fact == .agreed .creditorAndIncoming false true)
  let f := makeFile i.raw.terms ⟨1,1⟩ (storyCut i.raw.asOf) 3 (xs.filterMap storyRow)
      (signed.map stamp) (if release then .release else .ordinary)
  let refusals := xs.filterMap fun e =>
    if e.fact == .releaseDeclined 3 true then
      some (Message.mk f.agreement.ref .declineRelease 20 10 (stamp e) (.received (stamp e)) (stamp e))
    else none
  {f with
    facts := {f.facts with messages := refusals},
    debt := {f.debt with exercise := {maturity := .fixed ⟨7,7,by decide⟩}}}
def storyState (day : Nat) :=
  let f := storyFile (Examples.sample day)
  let m := storyCut day
  ((f.atTime m m).map (fun v => (v.1.account.remaining,
    v.1.thirdSuretyPayments.map (fun a => (a.payer,a.forParty,a.time.day,a.receipt.amount)))),
    (f.internalAt m m).map (fun b => (b.transferred,b.reimbursed)))

theorem sampleRun :
    storyState 15 = (.ok (100,[]),.ok (0,0)) ∧
    storyState 16 = (.ok (75,[(40,20,16,25)]),.ok (0,0)) ∧
    storyState 17 = (.ok (45,[(40,20,16,25)]),.ok (30,0)) ∧
    storyState 18 = (.ok (45,[(40,20,16,25)]),.ok (30,0)) ∧
    storyState 20 = (.ok (0,[(40,20,16,25)]),.ok (55,0)) ∧
    enquire (Examples.sample 15) 16 .suretyRight = .ok (100,0,.error .noSource) ∧
    enquire (Examples.sample 16) 16 .suretyRight = .ok (75,0,.ok ⟨16,.suretyRight,40,20,25,0⟩) ∧
    enquire (Examples.sample 16) 17 (move 30) = .ok (75,0,.error .noSource) ∧
    enquire (Examples.sample 17) 17 (move 30) = .ok (45,0,.ok ⟨17,move 30,30,20,30,0⟩) ∧
    enquire (Examples.sample 18) 17 (.incomingRight 30 true) = .ok (45,0,.error .notSoleFull) ∧
    enquire (Examples.sample 20) 17 (move 30) = .ok (0,0,.ok ⟨17,move 30,30,20,30,0⟩) ∧
    enquire (Examples.sample 20) 20 (move 25) = .ok (0,0,.error .outsideScope) ∧
    enquire (Examples.sample 20) 20 .equalPair = .ok (0,0,.error .notSoleFull) := by
  repeat' first | apply And.intro | rfl

def tOld (i : Input) := statutoryTotals (storyFile i) (storyCut i.raw.asOf)
def t41 := Examples.test Examples.newPays 4
def t42 := Examples.test Examples.returned 5 Examples.rec
def t43 := Examples.test Examples.partPaid 4
def t44 := Examples.odd

theorem t41Thru44 :
    tOld t41 = .ok (100,0,0,duty 20 30 100,none) ∧
    enquire t41 4 .equalPair = .ok (0,0,.ok ⟨4,.equalPair,30,20,50,0⟩) ∧
    enquire t41 4 (.incomingRight 100 true) = .ok (0,0,.ok ⟨4,.incomingRight 100 true,30,20,100,0⟩) ∧
    tOld t42 = .ok (100,15,0,duty 20 30 85,none) ∧
    enquire t42 4 (.incomingRight 100 true) = .ok (0,0,.ok ⟨4,.incomingRight 100 true,30,20,100,15⟩) ∧
    enquire t42 4 .equalPair = .ok (0,0,.error .incompatible) ∧
    tOld t43 = .ok (30,0,0,duty 20 30 30,none) ∧
    enquire t43 4 (move 30) = .ok (70,0,.ok ⟨4,move 30,30,20,30,0⟩) ∧
    enquire t43 4 (.incomingRight 30 true) = .ok (70,0,.error .notSoleFull) ∧
    tOld t44 = .ok (101,0,0,duty 20 30 101,none) ∧
    enquire t44 4 .equalPair = .ok (0,0,.error .indivisible) ∧
    enquire t44 4 (.agreedShare 51) = .ok (0,0,.ok ⟨4,.agreedShare 51,30,20,50,0⟩) := by
  repeat' first | apply And.intro | rfl

def z13 := ZCases.badSource [VChecks.rec 5 4]
def z13Old := makeFile z13.raw.terms ⟨1,1⟩ ⟨5,5⟩ 3
   (external .principal (VChecks.e 4 4 (.paid 3 1 2 100))).toList (some ⟨3,3⟩)
def asUnknown (i : Input) :=
  match Model.evaluate i with
  | .error (.money (.unknown id _)) => some id
  | _ => none

theorem zReimbursements :
    asUnknown (ZCases.badSource [VChecks.rec 5 5]) = some 5 ∧
    asUnknown (ZCases.badSource [VChecks.rec 5 4,VChecks.rec 5 4]) = some 5 ∧
    z13.raw.events = [VChecks.op,VChecks.sec,VChecks.ag,VChecks.e 4 4 (.paid 3 1 2 100),
      VChecks.e 5 5 (.paid 2 3 2 15)] ∧
    recN z13Old ⟨5,5⟩ 15 = .ok (some (duty 2 3 35)) ∧
    enquire z13 4 .equalPair = .ok (0,0,.ok ⟨4,.equalPair,3,2,50,15⟩) ∧
    enquire z13 4 (move 100) = .ok (0,0,.error .incompatible) ∧
    asUnknown {caseN 2 2 with rules := {VChecks.p with funds := .unverified}} = some 3 ∧
    Model.evaluate {caseN 2 2 with through := some 2} = .error (.incomplete (some 2) 3) ∧
    (fileN 2 2).internalAt cut ⟨4,4⟩ = .error .incomplete ∧
    enquire (caseN 2 2) 2 .refund = .ok (0,0,.error .noExpense) ∧
    enquire (caseN 2 2) 3 .refund = .ok (0,0,.error .noExcess) := by
  repeat' first | apply And.intro | rfl

end Compare.D
