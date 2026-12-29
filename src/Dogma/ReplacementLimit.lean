import Dogma.SubstitutionTime



set_option autoImplicit false
namespace Dogma.Optional.Time
open Alternative

def overlap (a : Case) (z : Pair) (t : Moment) (s : Step) (ask : Option Step) :=
  barrier a z t s ask && ask.any (fun e => e.time == s.time)

def priorBarrier (a : Case) (z : Pair) (t : Moment) (s : Step) (ask : Option Step) :=
  barrier a z t s ask && ask.any (fun e => e.time.earlier s.time)

def alreadyBlocked (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) (s : Step) :=
  (r == .firstDemand && priorBarrier a z t s h.demand) ||
  ((r == .firstDemand || r == .litigation) && priorBarrier a z t s h.suit)

def undecided (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) (s : Step) :=
  !alreadyBlocked r a z t h s && matchesStep a z.backup t a.d a.k s &&
    ((r == .firstDemand && overlap a z t s h.demand) ||
     ((r == .firstDemand || r == .litigation) && overlap a z t s h.suit))

def tie (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) :=
  !principalBegun a z h && !commenced r a z t h &&
    ((startOf h).any (undecided r a z t h) || h.primary.any (undecided r a z t h))

theorem timely (r a z t h) (j : principalBegun a z h=true) : tie r a z t h=false := by
  simp [tie,j]

theorem noTie (r a z t h s) (atStart : startOf h = some s)
    (earlier : alreadyBlocked r a z t h s = true)
    (other : h.primary.any (undecided r a z t h)=false) : tie r a z t h = false := by
  rw [tie,other,atStart]
  simp [Option.any,undecided,earlier]

inductive Reply where
  | inconsistent | outside | priorityOpen | lateAcceptance | replacementDone | demand | noTitleHere
  deriving Repr, DecidableEq

def reply (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) :=
  if !compatible h then Reply.inconsistent
  else if !fits a z || !a.fromTime.through t then Reply.outside
  else if discrepancy a z t h then .inconsistent
  else if tie r a z t h then .priorityOpen
  else if settled r a z t h then .replacementDone
  else if settled .observed a z t h then .lateAcceptance
  else if claim r a z t h then .demand else .noTitleHere

theorem reply_iff (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) :
    reply r a z t h = .demand ↔
      Structure a z ∧ a.fromTime.through t = true ∧ tie r a z t h = false ∧
      ¬ Settled r a z t h ∧ ¬ Settled .observed a z t h ∧ Available r a z t h := by
  by_cases bad : discrepancy a z t h=true
  · simp [reply,bad,←claim_iff,claim]
    repeat' first | split | simp_all
  by_cases ok : compatible h=true
  · simp only [reply,ok,bad,Bool.not_true,Bool.false_eq_true,if_false,← claim_iff,← settled_iff,← fits_iff]
    repeat' first | split | simp_all [and_assoc]
    intro f g; simp_all
  · have impossible : ¬Available r a z t h := fun x => ok ((compatible_iff _).mpr x.1)
    cases k : compatible h <;> simp_all [reply]

theorem no_repeat (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History)
    (actual : Settled .observed a z t h) :
    reply r a z t h ≠ .demand := by
  intro w; exact ((reply_iff _ _ _ _ _).mp w).2.2.2.2.1 actual

theorem noDouble (r a z t h b) (linked : h.tender=some b) (done : completedOn a z t b=true) :
    reply r a z t h ≠ .demand := by
  obtain ⟨good,_,taken⟩ := (completedOn_iff ..).mp done
  have hr : Begun .observed a z t h b.start := by
    simp [Begun,good.2.1]
  exact no_repeat r a z t h ⟨b,linked,fromTender h b linked,hr,good,taken⟩

def start (d k : Nat) (act := work) : Step := ⟨1,17,⟨d,k⟩,⟨17,10,20,act,none⟩⟩
def ask (d k : Nat) : Step := ⟨2,17,⟨d,k⟩,⟨17,20,10,sum,none⟩⟩
def tenderAt (d k : Nat) (accepted : Bool) : Tender :=
  ⟨start d k,⟨3,17,⟨12,2⟩,⟨17,10,20,.work 7,1⟩⟩,true,
    if accepted then some ⟨4,17,⟨12,3⟩,⟨17,20,10,work,some 3⟩⟩ else none⟩

def blank : History := ⟨none,none,none,none,none⟩
def dispute := {terms with deadline:=⟨5,4⟩}
def filing := {ask 7 1 with uid:=9}
def disputeAt (d k : Nat) := {blank with reserve:=some (start d k),suit:=some filing}
def late := disputeAt 6 4
def early := disputeAt 5 4
def afterNotice := {late with demand:=some (ask 6 3)}
def test (r : Rule) (h : History) (t := Moment.mk 7 2) := reply r dispute clause t h

theorem tension :
    test .literal early = .demand ∧ test .deadline early = .noTitleHere ∧
    test .deadline blank ⟨5,4⟩ = .noTitleHere ∧ test .deadline blank ⟨5,5⟩ = .demand ∧
    test .deadline {blank with primary:=some (start 5 4 sum)} = .noTitleHere ∧
    test .deadline {blank with primary:=some (start 5 5 sum)} = .demand ∧
    test .deadline late = .demand ∧ test .litigation late = .noTitleHere ∧
    test .firstDemand late = .noTitleHere ∧ test .firstDemand afterNotice = .demand ∧
    test .litigation afterNotice = .noTitleHere ∧
    test .firstDemand {late with demand:=some (ask 6 4)} = .priorityOpen ∧
    test .firstDemand {late with demand:=some (ask 6 5)} = .noTitleHere ∧
    test .firstDemand {late with demand:=some {ask 6 3 with deal:=18}} = .noTitleHere ∧
    test .litigation (disputeAt 7 2) = .demand ∧
    test .literal {early with tender:=some (tenderAt 5 4 true)} ⟨12,4⟩ = .replacementDone ∧
    test .deadline {late with tender:=some (tenderAt 6 4 true)} ⟨12,4⟩ = .lateAcceptance := by
  repeat' first | apply And.intro | rfl

theorem bothBegun :
    let old := {disputeAt 7 1 with primary:=some {start 5 4 sum with uid:=8}}
    test .firstDemand old ⟨7,0⟩ = .noTitleHere ∧
    test .firstDemand old ⟨7,1⟩ = .noTitleHere ∧
    test .firstDemand old ⟨7,2⟩ = .noTitleHere ∧
    test .firstDemand {old with primary:=some {start 5 5 sum with uid:=8}} ⟨7,1⟩ =
      .priorityOpen := by
  repeat' first | apply And.intro | rfl

theorem earlierDemand :
    let h := {disputeAt 7 1 with demand:=some (ask 6 3)}
    test .firstDemand h = .demand ∧
    test .litigation h = .priorityOpen ∧
    test .firstDemand {h with tender:=some (tenderAt 7 1 true)} ⟨12,3⟩ = .lateAcceptance ∧
    test .firstDemand {h with demand:=some (ask 7 1),suit:=some {ask 6 3 with uid:=9}} =
      .demand ∧
    test .firstDemand {h with demand:=some {ask 6 3 with deal:=18}} = .priorityOpen ∧
    test .firstDemand {h with demand:=some (ask 5 4)} = .priorityOpen := by
  repeat' first | apply And.intro | rfl

theorem oneStart :
    let p := tenderAt 5 4 true
    let h := {blank with tender:=some p}
    completedOn dispute clause ⟨12,4⟩ p=true ∧
    test .literal h ⟨12,4⟩=.replacementDone ∧ test .deadline h ⟨12,4⟩=.replacementDone ∧
    test .literal h ⟨12,2⟩=.demand ∧ test .deadline h ⟨12,2⟩=.noTitleHere ∧
    test .literal {h with reserve:=some p.start} ⟨12,4⟩=.replacementDone ∧
    test .literal {h with reserve:=some (start 6 4)} ⟨12,4⟩=.inconsistent ∧
    test .literal {h with demand:=some {ask 7 1 with uid:=3}} ⟨12,4⟩=.inconsistent ∧
    test .deadline {blank with tender:=some (tenderAt 6 4 true)} ⟨12,4⟩=.lateAcceptance := by
  repeat' first | apply And.intro | rfl

namespace Archive

def dated (how : Nat) := if how == 0 then Rule.deadline else .observed
def attempt (day receipt : Nat) : History :=
  if day == 0 then blank else {blank with reserve:=some (start day 3),tender:=some (tenderAt day 3 (receipt == 1))}


def title (day how s recd : Nat) :=
  claim (dated how) terms clause ⟨day,3⟩ (attempt s recd)
def question (day how s recd : Nat) :=
  reply (dated how) terms clause ⟨day,3⟩ (attempt s recd)

theorem distinction :
    title 9 0 8 1 = false ∧ title 9 0 9 1 = true ∧ title 9 1 9 1 = false ∧
    title 12 0 9 1 = true ∧ question 12 0 9 1 = .lateAcceptance ∧
    question 12 1 9 1 = .replacementDone ∧ question 12 0 9 0 = .demand ∧
    question 12 0 8 1 = .replacementDone ∧ question 12 0 8 0 = .noTitleHere := by
  repeat' first | apply And.intro | rfl

end Archive
end Dogma.Optional.Time
