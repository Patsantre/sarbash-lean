import Dogma.CessionDefenceTrials
import Dogma.CashObligation
set_option autoImplicit false
namespace Dogma.Cession.Defence
open Mail



structure Obstacle where
  against : Person
  start : Moment
  untilTime : Option Moment
  required : Bool
  indispensable : Bool
  ready : Bool
  deriving DecidableEq, Repr

def obstacle (r : Right) (x : Obstacle) : Delay :=
  ⟨r.b.key,r.b.debtor,x.against,r.terms.due,x.start,x.untilTime,none,x.required,
    x.indispensable,x.ready,Foreign.cashBond r.b⟩



def atPeriod (v : Reading) (r : Right) (b : Box) (xs : List (Item Action)) (k : Kind)
    (x : Obstacle) (period available learned submitted t : Moment) := do
  if !(period.through submitted && submitted.through t) then none else
  let prior ← review r b period xs
  let finish ← review r b submitted xs
  let d := obstacle prior.current x
  some (if response v finish b k d period available learned submitted t
        then prior.current.b.units else 0)

theorem snapshot (v r b xs k x period available learned submitted t n) (pos : 0<n) :
    atPeriod v r b xs k x period available learned submitted t=some n ↔
    period.through submitted=true ∧ submitted.through t=true ∧
    ∃ prior finish, review r b period xs=some prior ∧ review r b submitted xs=some finish ∧
      response v finish b k (obstacle prior.current x) period available learned submitted t=true ∧
      prior.current.b.units=n := by
  simp only [atPeriod,Option.bind_eq_bind,Option.bind_eq_some,Option.some.injEq]
  cases period.through submitted <;> cases submitted.through t <;>
    simp only [Bool.and_true,Bool.and_false,Bool.not_true,Bool.not_false,if_true,
      Bool.false_eq_true,if_false,true_and,false_and,not_true_eq_false,iff_false]
  all_goals try (intro h;cases h)
  simp only [Option.bind_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨p,g,f,i,a⟩
    split at a
    · exact ⟨p,f,g,i,by assumption,a⟩
    · omega
  · rintro ⟨p,f,g,i,a,l⟩
    exact ⟨p,g,f,i,by rw [if_pos a,l]⟩

theorem balanceAt (v r b xs k x period available learned submitted t n) (pos : 0<n)
    (ok : atPeriod v r b xs k x period available learned submitted t=some n) :
    ∃ prior, review r b period xs=some prior ∧
      n+prior.toHolder+prior.toOthers=r.b.units ∧ 0<prior.current.b.units ∧
      (k=.interest ∨ k=.damagesInterest) := by
  obtain ⟨_,_,p,f,h,_,d,q⟩ := (snapshot _ _ _ _ _ _ _ _ _ _ _ _ pos).mp ok
  exact ⟨p,h,q ▸ (no_duplicate _ _ _ _ _ h).1,q.symm ▸ pos,((invoke ..).mp d).2.2.1⟩

namespace Trials
open Mail.Trials Cession.Trials

def back (a : Person) := {lastMove with next:=a}
def atReturn (k : Person) (v : Defence.Reading) (p := intermediate) :=
  file .notified v right (inbox (letter (back k) 7 8 3 :: letters.letters))
    (trail++[changeOf (back k)]) p k ⟨9,5⟩ ⟨10,0⟩

theorem roundTrip :
    atReturn 6 .basis=some true ∧ atReturn 6 .held=some true ∧
    atReturn 6 .basis {intermediate with available:=⟨8,2⟩}=some true ∧
    atReturn 6 .held {intermediate with available:=⟨8,2⟩}=some false ∧
    atReturn 6 .basis (since ⟨5,1⟩)=some false ∧
    atReturn 3 .basis (plea 2)=some true ∧ atReturn 3 .held (plea 2)=some true ∧
    atReturn 3 .basis {plea 2 with arisen:=⟨5,3⟩,available:=⟨5,3⟩,learned:=⟨8,2⟩}=some false := by
  repeat' first | apply And.intro | rfl

def missing : Obstacle := ⟨6,⟨6,3⟩,some ⟨6,5⟩,true,true,true⟩
def payments (slot n : Nat) (k := 6) := trail++[payAt 50 k n 6 slot]
def endState (slot : Nat) := review right letters ⟨9,5⟩ (payments slot 100)
def thenDue (slot n : Nat) (who := 6) (kind := Kind.interest) :=
  atPeriod .basis right letters (payments slot n who) kind missing
    ⟨6,4⟩ ⟨6,4⟩ ⟨8,2⟩ ⟨9,5⟩ ⟨10,0⟩

theorem earlierPayment :
    endState 2=endState 5 ∧ (endState 2).map (·.current.b.units)=some 0 ∧
    thenDue 2 100=some 0 ∧ thenDue 4 100=some 0 ∧ thenDue 5 100=some 100 ∧
    thenDue 2 40=some 60 ∧ thenDue 2 40 7=some 60 ∧ thenDue 2 40 9=some 100 ∧
    thenDue 2 40 6 .principal=some 0 := by
  repeat' first | apply And.intro | rfl

theorem notFinal :
    ¬∃ answer : Option State → Option Nat, ∀ i, answer (endState i)=thenDue i 100 := by
  rintro ⟨a,g⟩
  have e : thenDue 2 100=thenDue 5 100 := (g 2).symm.trans (earlierPayment.1 ▸ g 5)
  rw [earlierPayment.2.2.1,earlierPayment.2.2.2.2.1] at e
  cases e
end Trials
end Dogma.Cession.Defence
