import Dogma.AfterPetition
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Dogma.Joined.Payments.AfterPetition.Tests
open Story (story step setoff free covered)
open Trial (extra)



def root : Events := {story with
  security := {story.security with limit := 50}
  cash := ⟨5,41,step 6,⟨11,1,3,.money 7,10⟩⟩
  other := {story.other with obligor := 3}
  court := {story.court with filed := step 11,amount := 20}
  closing := {story.closing with when := step 13,known := step 13}}

def cashOnly (n : Nat) (xs : List (Item Delivery) := []) : File :=
  ⟨{root with
    cash := {root.cash with what := {root.cash.what with units := n}},
    letter := setoff 20 none},xs⟩

def amount (b : File) := (answer b (.filed 0) none free).map fun d =>
  (d.journal.final.openDebt,d.journal.final.secured,d.journal.excess)

theorem halves : amount (cashOnly 50) = some (50,50,0) := by rfl

theorem boundary :
    amount (cashOnly 49) = some (51,50,0) ∧
    amount (cashOnly 51) = some (49,49,0) ∧
    amount (cashOnly 70) = some (30,30,0) ∧
    amount (cashOnly 49 [extra 10 1,extra 12 20 3 9]) = some (30,30,0) ∧
    amount (cashOnly 101) = some (0,0,1) := by
  repeat' first | apply And.intro | rfl



def ten : Events := {(cashOnly 4).original with
  principal := {root.principal with amount := 10}
  security := {root.security with limit := 5}
  court := {root.court with amount := 1}}

def small (t n : Nat) : File := ⟨ten,[extra t n]⟩

def pair (b : File) (r : Numbering := .filed 0) (p : Plan := free) :=
  (answer b r none p).map (fun d => (d.preserved,d.broad))

def gross (t n : Nat) : Windup.Security.Coverage :=
  ⟨⟨ten.right.acquired.b,ten.closing,[ten.cash,extra t n]⟩,ten.principal.key,
    contract ten (first ten),ten.principal.currency⟩

def raw (t n l : Nat) :=
  Windup.Security.Reach.pair {} (gross t n) [{ten.answerTo with lo := l,hi := l+1}]
    ten.closing.when ten.observed ten.noSuccessor

theorem rebase :
    pair (small 10 1) = some (1,5) ∧ pair (small 10 2) = some (1,4) ∧
    pair (small 10 2) (.initial 0) = some (0,0) ∧
    pair (small 10 2) (.initial 1) = some (1,4) ∧
    raw 10 2 0 = some (0,0) ∧ raw 10 2 1 = some (1,4) ∧
    pair (small 12 1) = some (1,5) ∧ pair (small 12 2) = some (0,0) ∧
    pair (small 12 2) .closing = some (1,4) ∧
    pair (small 12 2) (.filed 1) = some (1,4) ∧
    raw 12 1 0 = some (1,5) ∧ raw 12 2 0 = some (0,0) ∧
    (Payments.evaluate (small 12 2)).refusal = some (.badRows [extra 12 2]) := by
  repeat' first | apply And.intro | rfl

theorem cannotReplace :
    (record (small 12 1) free).atFiling = ⟨6,5⟩ ∧
    (record (small 12 2) free).atFiling = ⟨6,5⟩ ∧
    (record (small 12 2) free).final = ⟨4,4⟩ ∧
    testUnit ten free (record (small 12 2) free) (.filed 0) 0 = false ∧
    testUnit ten free (record (small 12 2) free) (.filed 0) 1 = false ∧
    testUnit ten free (record (small 12 2) free) .closing 1 = true ∧
    (record (small 12 2) free).charges ten 0 = 1 ∧
    (record (small 12 2) free).charges ten 1 = 0 := by
  repeat' first | apply And.intro | rfl

def ask (q : Nat) : File := ⟨{root with court := {root.court with amount := q}},[]⟩
def plus (t n : Nat) : File := ⟨root,[extra t n]⟩

def read (b : File) (p : Plan) :=
  (answer b (.filed 0) none p).map fun d =>
    (d.journal.snapshot.setoff.used,d.journal.atFiling.secured,
      d.journal.final.openDebt,d.journal.final.secured,d.preserved,d.broad,d.journal.excess)

theorem part :
    read (ask 20) free = some (20,50,70,50,20,50,0) ∧
    read (ask 20) covered = some (20,30,70,30,20,30,0) ∧
    pair (ask 29) (.filed 0) covered = some (29,30) ∧
    pair (ask 30) (.filed 0) covered = some (30,30) ∧
    pair (ask 31) (.filed 0) covered = some (30,30) ∧
    (evaluate (ask 0) (.filed 0)).refusal = some (.original .outside) ∧
    read (plus 10 41) free = some (20,29,29,29,20,29,0) ∧
    read (plus 12 41) free = some (20,50,29,29,0,0,0) ∧
    read (plus 12 41) covered = some (20,30,29,29,19,29,0) ∧
    pair (plus 12 41) (.initial 0) covered = some (0,0) := by
  repeat' first | apply And.intro | rfl

def long : Events := {root with
  observed := step 18,
  closing := {root.closing with when := step 16,known := step 17}}
def many : File := ⟨long,[extra 7 5,extra 10 16 3 9,extra 12 19 3 10,extra 14 1 3 11]⟩
def twice : File := ⟨long,[extra 12 70,extra 14 70 3 9]⟩
def audit (b : File) (p : Plan) :=
  (answer b (.filed 0) none p).map fun d =>
    d.journal.receipts.map fun e => (e.actual.uid,e.used,e.unapplied,e.after.secured)

theorem oneLedger :
    read many free = some (20,49,29,29,0,0,0) ∧
    read many covered = some (20,30,29,29,19,29,0) ∧
    audit many covered = some [(5,10,0,50),(8,5,0,50),(9,16,0,30),(10,19,0,30),(11,1,0,29)] ∧
    audit twice covered = some [(5,10,0,50),(8,70,0,0),(9,0,70,0)] ∧
    read twice covered = some (20,30,0,0,0,0,70) ∧
    read (plus 7 71) free = some (19,0,0,0,0,0,0) ∧
    read (plus 10 71) free = some (20,0,0,0,0,0,1) ∧
    read (plus 12 71) free = some (20,50,0,0,0,0,1) ∧
    read ⟨root,[extra 12 41 2]⟩ covered = some (20,30,70,30,20,30,41) := by
  repeat' first | apply And.intro | rfl


def papers (q : Papers) : File := ⟨{root with court := q},[extra 12 1]⟩
def wrong := {extra 12 1 with what := {(extra 12 1).what with giver := 3}}
def badKey := {extra 12 1 with what := {(extra 12 1).what with forKey := 12}}

theorem refusals :
    (evaluate (plus 9 1) (.filed 0)).refusal = some (.badRows [extra 9 1]) ∧
    (evaluate (plus 11 1) (.filed 0)).refusal = some (.badRows [extra 11 1]) ∧
    (evaluate (plus 13 1) (.filed 0)).refusal = some (.badRows [extra 13 1]) ∧
    (evaluate (plus 14 1) (.filed 0)).refusal = some (.badRows [extra 14 1]) ∧
    (evaluate ⟨root,[extra 12 1 3 4]⟩ (.filed 0)).refusal = some (.badRows [extra 12 1 3 4]) ∧
    (evaluate ⟨root,[extra 10 1,extra 12 1]⟩ (.filed 0)).refusal = some .orderOrId ∧
    (evaluate ⟨root,[extra 12 1,extra 10 1 3 9]⟩ (.filed 0)).refusal = some .orderOrId ∧
    (evaluate ⟨root,[wrong]⟩ (.filed 0)).refusal = some (.badRows [wrong]) ∧
    read ⟨root,[badKey]⟩ free = some (20,50,70,50,20,50,1) ∧
    (evaluate (papers {root.court with filed := step 13}) (.filed 0)).refusal =
      some (.original .wrongOrder) := by
  repeat' first | apply And.intro | rfl

theorem route :
    pair (papers root.court) = some (20,50) ∧
    pair (papers {root.court with route := .mandatoryPretrialClaim}) = some (20,50) ∧
    pair (papers {root.court with route := .informalDemand}) = some (0,0) ∧
    pair (papers {root.court with security := 12}) = some (0,0) ∧
    pair (papers {root.court with respondent := 3}) = some (0,0) ∧
    pair (papers {root.court with lender := 2}) = some (0,0) ∧
    pair (papers {root.court with debt := 12}) = some (0,0) ∧
    pair (papers {root.court with filed := step 14}) = some (0,0) := by
  repeat' first | apply And.intro | rfl

def clear : Backstop.Inquiry := ⟨Backstop.ticket long,.expiredWithoutPlea,.notExpired⟩
def effects (x : Option Backstop.Inquiry) :=
  (answer many (.filed 0) x covered).map fun d =>
    (d.preserved,d.broad,d.withinClaim,d.entireBalance)

theorem pleas :
    effects (some clear) = some (19,29,some 19,some 29) ∧
    effects (some {clear with personal := .expiryPleadedBySurety}) = some (19,29,some 0,some 0) ∧
    effects (some {clear with borrowed := .expiryPleadedBySurety}) = some (19,29,some 0,some 0) ∧
    effects (some {clear with caseId := {clear.caseId with security := 12}}) =
      some (19,29,none,none) ∧ effects none = some (19,29,none,none) := by
  repeat' first | apply And.intro | rfl

def depleted : File := ⟨{root with
  other := {root.other with amount := 50}
  letter := setoff 50},[extra 12 1]⟩
def openCase : File := ⟨{root with other := {root.other with noBar := .unknown}},[extra 12 1]⟩

theorem exhausted :
    read depleted covered = some (50,0,39,0,0,0,0) ∧
    read depleted free = some (50,40,39,39,19,39,0) ∧
    (answer depleted (.filed 0) none covered).map (fun d =>
      ((view depleted.original d).face,(view depleted.original d).atClose)) = some (some 39,some 0) ∧
    read openCase covered = some (20,30,69,30,20,30,0) ∧
    read openCase {covered with noBar := false} = some (0,50,89,50,20,50,0) ∧
    (evaluate openCase (.filed 0)).rows.length = 12 := by
  repeat' first | apply And.intro | rfl

def left := build many (.filed 0) (some clear) free
def right := build many (.filed 0) (some clear) covered
def mixed : Decision := {right with plan := free}
def forged : Decision := {right with preserved := 20, withinClaim := some 20}


theorem noMix :
    let rows := (evaluate many (.filed 0) (some clear)).rows
    left ∈ rows ∧ right ∈ rows ∧ left.journal.final = right.journal.final ∧
    mixed ∉ rows ∧ forged ∉ rows ∧ ¬Supported many (.filed 0) (some clear) forged := by
  have a := ((sameAnswer many (.filed 0) (some clear) free left).mp rfl).1
  have b := ((sameAnswer many (.filed 0) (some clear) covered right).mp rfl).1
  have u : mixed ∉ (evaluate many (.filed 0) (some clear)).rows := by
    intro m
    have e : (49 : Nat) = 30 := congrArg (fun d : Decision => d.journal.atFiling.secured)
      (unique _ _ _ _ _ a m rfl)
    cases e
  have v : forged ∉ (evaluate many (.filed 0) (some clear)).rows := by
    intro m
    have e : (19 : Nat) = 20 := congrArg Decision.preserved (unique _ _ _ _ _ b m rfl)
    cases e
  exact ⟨a,b,rfl,u,v,mt (criterion ..).mpr v⟩

end Dogma.Joined.Payments.AfterPetition.Tests
