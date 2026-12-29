import Dogma.EndScope
import Dogma.PenaltySameCash




set_option autoImplicit false

namespace Dogma.ExitInKind
open Redress Redress.Release
open Redress.Release.Penalty.Series (Row received)

structure Letter where
  question : Unilateral.Question
  note : Item Unilateral.Notice
  debt : Key
  reached : Bool
  procedure : Bool
  delay : Bool
  lostByDelay : Bool
  deriving Repr, DecidableEq

def Letter.event (l : Letter) : EndScope.Event :=
  ⟨l.debt,.request,l.note.time,l.note.what.fromParty,false,l.reached,l.procedure⟩

def subject (s : Nature.Suit) : EndScope.Obligation :=
  ⟨s.obligation,3,false,true,.changed⟩

def permission (l : Letter) :=
  Unilateral.exercise .notAll l.question [l.note] 0 true l.note.time &&
  decide (Unilateral.Ground.agreement ∈ Unilateral.grounds .notAll l.question)

def limit (s : Nature.Suit) (l : Letter) (t : Moment) :=
  let a := subject s
  EndScope.finish .act .express a [⟨.agreement,none,l.debt,.request,permission l⟩]
    l.event (EndScope.whole a) t

def Agreed (l : Letter) :=
  Unilateral.Power .notAll l.question .agreement ∧
  l.note.deal=l.question.c.deal ∧ l.note.what=Unilateral.required l.question ∧
  l.question.prior=false

theorem permission_iff (l) : permission l=true ↔ Agreed l := by
  simp [permission,Unilateral.exercise_iff,Unilateral.grounds_iff,
    Unilateral.matures,Moment.earlier,Moment.through,Agreed]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨⟨_,h.1⟩,h.2⟩,h.1⟩⟩

def addressed (s : Nature.Suit) (l : Letter) :=
  l.note.deal==s.obligation.deal && l.debt==s.obligation.key &&
  l.note.what==Unilateral.Notice.mk s.obligation.creditor s.obligation.debtor .leave &&
  l.reached && l.procedure

def Addressed (s : Nature.Suit) (l : Letter) :=
  l.note.deal=s.obligation.deal ∧ l.debt=s.obligation.key ∧
  l.note.what=Unilateral.Notice.mk s.obligation.creditor s.obligation.debtor .leave ∧
  l.reached=true ∧ l.procedure=true

theorem addressed_iff (s l) : addressed s l=true ↔ Addressed s l := by
  simp [addressed,Addressed,and_assoc]

theorem limit_iff (s l t) (a : Addressed s l) :
    limit s l t=some 0 ↔
    0<s.obligation.units ∧ l.note.time.through t=true ∧ Agreed l := by
  obtain ⟨_,key,note,reached,procedure⟩ := a
  simp [limit,EndScope.finish,EndScope.inside,EndScope.whole,EndScope.fits,
    EndScope.source,EndScope.performed,Letter.event,subject,key,note,reached,
    procedure,permission_iff,and_assoc]



def Letter.delayNotice (l : Letter) : Refusal :=
  ⟨l.note.deal,l.debt,l.note.what.fromParty,l.note.what.toParty,
   l.note.time,l.delay,l.lostByDelay⟩

def trigger (s : Nature.Suit) (xs : List Row) (t : Moment) (l : Letter) :=
  addressed s l && Nature.alive s l.note.time &&
  decide (volume s.obligation l.note.time (received xs) < s.obligation.units) &&
  (limit s l t == some 0 || effective s t l.delayNotice)

def Lawful (s : Nature.Suit) (xs : List Row) (t : Moment) (l : Letter) :=
  Addressed s l ∧ l.note.time.through t=true ∧
  (∀ d, s.completed=some d → l.note.time.earlier d=true) ∧
  (∀ d, s.closed=some d → l.note.time.earlier d=true) ∧
  (∃ n, Received s.obligation l.note.time (received xs) n ∧ n<s.obligation.units) ∧
  (Agreed l ∨ (s.due.earlier l.note.time=true ∧ l.delay=true ∧ l.lostByDelay=true))

theorem trigger_iff (s xs t l) : trigger s xs t l=true ↔ Lawful s xs t l := by
  by_cases a : Addressed s l
  · have d : effective s t l.delayNotice=true ↔
        s.due.earlier l.note.time=true ∧ l.note.time.through t=true ∧
        l.delay=true ∧ l.lostByDelay=true ∧ Nature.alive s l.note.time=true := by
      obtain ⟨deal,key,note,_,_⟩ := a
      simp [effective,Letter.delayNotice,deal,key,note,and_assoc]
    simp only [trigger,Lawful,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      addressed_iff,a,true_and,decide_eq_true_eq,limit_iff s l t a,d,
      ← received_iff,exists_eq_left',Nature.alive_iff,and_assoc]
    constructor
    · rintro ⟨c,k,h,⟨_,atT,p⟩|⟨due,atT,q,w,_⟩⟩
      · exact ⟨atT,c,k,h,.inl p⟩
      · exact ⟨atT,c,k,h,.inr ⟨due,q,w⟩⟩
    · rintro ⟨atT,c,k,h,p|⟨due,q,w⟩⟩
      · exact ⟨c,k,h,.inl ⟨Nat.zero_lt_of_lt h,atT,p⟩⟩
      · exact ⟨c,k,h,.inr ⟨due,atT,q,w,c,k⟩⟩
  simp [trigger,Lawful,addressed_iff,a]

def noticeAt (s : Nature.Suit) (xs : List Row) (t : Moment) (l : Option Letter) :=
  (l.filter (trigger s xs t)).map fun e => e.note.time

theorem notice_iff (s xs t l u) :
    noticeAt s xs t l=some u ↔ ∃ e, l=some e ∧ Lawful s xs t e ∧ e.note.time=u := by
  cases l with
  | none => simp [noticeAt,Option.filter]
  | some e =>
    cases h : trigger s xs t e <;> simp [noticeAt,Option.filter,← trigger_iff,h]

end Dogma.ExitInKind
