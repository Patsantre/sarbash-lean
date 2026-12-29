import Dogma.CessionDemand
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Cession.Mail.WithoutLetter
open Demand




structure Case where
  right : Right
  mail : Box
  date : Moment
  moves : List (Item Action)
  inventory : Evidence

structure Reply where
  course : State
  move : Move
  dateReached : Bool
  mayWithhold : Bool
  onLetter : Option Demand.Report
  deriving Repr, DecidableEq

def answer (q : Case) (s : State) (m : Move) : Reply :=
  ⟨s,m,s.current.terms.due.through q.date,!clear q.mail q.date m,
    if seen q.mail q.date m then some (decideAt q.mail q.date m) else none⟩

def inspect (q : Case) : Option Reply := do
  let s ← review q.right q.mail q.date q.moves
  let m ← s.history.getLast?
  if q.inventory=.yes ∧ 0<s.current.b.units ∧ datesIn q.mail q.date s.history=true then
    some (answer q s m)
  else none

def DueTo (q : Case) (s : State) (m : Move) :=
  let es := q.moves.filter fun x => x.time.through q.date
  Trace.Admissible es ∧ History q.mail (beginAt q.right) es s ∧
  s.history.getLast?=some m ∧ q.inventory=.yes ∧ 0<s.current.b.units ∧
  ∀ z ∈ s.history, ConsistentDates q.mail z q.date

theorem actual (q s m) : DueTo q s m ↔
    review q.right q.mail q.date q.moves=some s ∧ s.history.getLast?=some m ∧
    q.inventory=.yes ∧ 0<s.current.b.units ∧ datesIn q.mail q.date s.history=true := by
  simp only [DueTo,checked,chainDates,and_assoc]

theorem inspect_iff (q y) :
    inspect q=some y ↔ DueTo q y.course y.move ∧ y=answer q y.course y.move := by
  rw [actual]
  simp only [inspect,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨s,h,m,x,u⟩
    split at u
    · rename_i g
      cases u
      exact ⟨⟨h,x,g⟩,rfl⟩
    contradiction
  rintro ⟨⟨h,x,g⟩,u⟩
  exact ⟨_,h,_,x,by rw [if_pos g]; exact congrArg some u.symm⟩

def Delay (q : Case) (m : Move) :=
  ¬OldLetter q.mail q.date m ∧ ¬Shown q.mail q.date m

theorem delay (b t m) : (!clear b t m)=true ↔ ¬OldLetter b t m ∧ ¬Shown b t m := by
  have clearCases := established b t m
  rw [Bool.not_eq_true',Bool.eq_false_iff,Ne,clearCases]
  exact not_or

theorem withholding (q s m) :
    (∃ y, inspect q=some y ∧ y.course=s ∧ y.move=m ∧ y.mayWithhold=true) ↔
    DueTo q s m ∧ Delay q m := by
  constructor
  · rintro ⟨y,h,rfl,rfl,g⟩
    obtain ⟨d,u⟩ := (inspect_iff ..).mp h
    have a := congrArg Reply.mayWithhold u
    exact ⟨d,(delay ..).mp (a.symm.trans g)⟩
  rintro ⟨d,g⟩
  exact ⟨answer q s m,(inspect_iff ..).mpr ⟨d,rfl⟩,rfl,rfl,(delay ..).mpr g⟩

theorem closed (q y) (h : inspect q=some y) :
    y.course.current.b.units+y.course.toHolder+y.course.toOthers=q.right.b.units ∧
    y.dateReached=y.course.current.terms.due.through q.date ∧
    0<y.course.current.b.units ∧
    (y.mayWithhold=true ↔ Delay q y.move) := by
  obtain ⟨d,u⟩ := (inspect_iff ..).mp h
  have balanceEq := (balance _ _ _ _ d.2.1).1
  refine ⟨by simpa [assigned,beginAt] using balanceEq,
    congrArg Reply.dateReached u,d.2.2.2.2.1,?_⟩
  rw [congrArg Reply.mayWithhold u]
  exact delay ..

theorem actualAndSeen (b t ms m) (k : ms.getLast?=some m) :
    Final b t ms m ↔ seen b t m=true := by
  refine ⟨fun h => h.1,?_⟩
  intro noticed
  rw [←last_iff]
  induction ms with
  | nil => contradiction
  | cons a ms ih =>
    cases ms with
    | nil =>
      change some a=some m at k
      cases k
      simp [last,noticed]
    | cons a' rest =>
      have t := ih k
      rw [last,t]

theorem original (q r) :
    inspectFile q.right q.mail q.date q.moves (q.inventory == .yes)=some r ↔
    ∃ y, inspect q=some y ∧ y.onLetter=some r := by
  rw [report_iff]
  constructor
  · rintro ⟨⟨s,h,last,full,n,k,w⟩,u⟩
    have known := (actual q s r.move).mpr ⟨h,k,eq_of_beq full,n,w⟩
    exact ⟨answer q s r.move,(inspect_iff ..).mpr ⟨known,rfl⟩,by
      simp only [answer,last.1,if_true]; exact congrArg some u.symm⟩
  rintro ⟨y,h,x⟩
  obtain ⟨d,u⟩ := (inspect_iff ..).mp h
  obtain ⟨z,k,v,n,w⟩ := (actual ..).mp d
  rw [congrArg Reply.onLetter u] at x
  change (if seen q.mail q.date y.move then some (decideAt q.mail q.date y.move) else none)=some r at x
  split at x
  · rename_i b
    cases x
    exact ⟨⟨_,z,(actualAndSeen _ _ _ _ k).mpr b,by simp [v],n,k,w⟩,rfl⟩
  contradiction

theorem distinction (q y) (h : inspect q=some y) :
    y.mayWithhold=true ∧ wait q.mail q.date y.move=false ↔
    (∀ x∈q.mail.letters, ¬Effective q.mail.view y.move q.date x) ∧
      ¬Shown q.mail q.date y.move := by
  rw [(closed _ _ h).2.2.2]
  have seenOld : OldLetter q.mail q.date y.move → seen q.mail q.date y.move=true := by
    rintro ⟨x,m,u,_⟩
    exact (notified ..).mpr ⟨x,m,u⟩
  have no : (∀ x∈q.mail.letters, ¬Effective q.mail.view y.move q.date x) ↔
      seen q.mail q.date y.move=false := by
    rw [Bool.eq_false_iff,Ne,notified]; simp
  rw [no]
  constructor
  · rintro ⟨d,w⟩
    have c := (delay ..).mpr d
    rw [wait,c,Bool.and_true] at w
    exact ⟨w,d.2⟩
  rintro ⟨w,e⟩
  exact ⟨⟨fun u => Bool.false_ne_true (w.symm.trans (seenOld u)),e⟩,by simp [wait,w]⟩

end Dogma.Cession.Mail.WithoutLetter
