import Dogma.ConditionalExit




set_option autoImplicit false
namespace Dogma.Conditions.Scope
open Unilateral

inductive Coverage where
  | delivery (allowed : List (Key × Moment))
  | rent (premises : Key)
  deriving DecidableEq, Repr

structure Clause where
  q : Question
  target : Coverage
  since : Moment
  lag : Nat
  deriving DecidableEq, Repr

structure Book where
  clause : Clause
  signed : List (Person × Clause)
  adequate : Bool
  deriving DecidableEq, Repr

structure Letter where
  terms : Clause
  which : Option Key
  notice : Item Notice
  deriving DecidableEq, Repr

def joined (b : Book) (l : Letter) :=
  let a := b.clause
  let c := a.q.c
  a == l.terms && decide ((c.first.id,a) ∈ b.signed) && decide ((c.second.id,a) ∈ b.signed)

def Signed (b : Book) (l : Letter) :=
  let a := b.clause
  let c := a.q.c
  a=l.terms ∧ (c.first.id,a) ∈ b.signed ∧ (c.second.id,a) ∈ b.signed

theorem joined_iff (b l) : joined b l=true ↔ Signed b l := by
  simp [joined,Signed,and_assoc]

def timetable (days : List (Key × Moment)) :=
  days.all fun a => days.all fun c => a.1 != c.1 || a.2 == c.2

def Unique (days : List (Key × Moment)) :=
  ∀ a ∈ days, ∀ c ∈ days, a.1=c.1 → a.2=c.2

theorem unique_iff (d) : timetable d=true ↔ Unique d := by
  simp only [timetable,Unique,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · intro h a x b y i
    exact (h a x b y).resolve_left (fun n => n i)
  · intro h a x b y
    by_cases i : a.1=b.1
    · exact Or.inr (h a x b y i)
    · exact Or.inl i

def choose (b : Book) (l : Letter) (i : Key) (u : Moment) :=
  match b.clause.target with
  | .rent _ => false
  | .delivery days =>
    joined b l && timetable days && decide ((i,u) ∈ days) &&
      period b.clause.q b.clause.since u b.clause.lag b.adequate i
        (l.which.toList.map (fun k => (k,l.notice)))

def Valid (b : Book) (l : Letter) :=
  let a := b.clause
  let q := a.q
  Signed b l ∧ b.adequate=true ∧ q.act=.leave ∧ q.c.first.id≠q.c.second.id ∧
  PowerAgreement q ∧ l.notice.deal=q.c.deal ∧ l.notice.what=required q ∧
  a.since.through l.notice.time=true

def effect (l : Letter) : Moment :=
  if l.terms.lag=0 then ⟨l.notice.time.day,l.notice.time.pos+1⟩
  else matures l.notice.time l.terms.lag

theorem elapsed (b l) (s : Signed b l) (t : Moment) :
    (effect l).through t=true ↔ l.notice.time.earlier t=true ∧
      (matures l.notice.time b.clause.lag).through t=true := by
  rw [s.1]
  by_cases h : l.terms.lag=0
  · simp [effect,matures,h,Moment.through_iff,Moment.before_iff]; omega
  · simp [effect,matures,h,Moment.through_iff,Moment.before_iff]; omega

theorem singleton (x : Item Notice) (t : Moment) :
    Trace.Admissible (through [x] t) := by
  rw [←Trace.ordered_iff]
  cases k : x.time.through t <;> simp [through,k,Trace.ordered]

theorem atPeriod (b l i u) : choose b l i u=true ↔
    (∃ dates, b.clause.target=.delivery dates ∧ Unique dates ∧ (i,u)∈dates) ∧
    l.which=some i ∧ Valid b l ∧ (effect l).through u=true := by
  by_cases v : Signed b l
  · cases p : b.clause.target with
    | rent n => simp [choose,p]
    | delivery dates =>
      cases j : l.which with
      | none => simp [choose,p,j,specific]
      | some k =>
        simp [choose,p,joined_iff,unique_iff,j,specific,singleton,Valid,v,elapsed b l v,and_assoc]
        all_goals simp [and_left_comm,and_assoc,and_comm]
  · cases p : b.clause.target <;> simp [choose,p,joined_iff,v,Valid]

def endLease (b : Book) (l : Letter) (property : Key) (t : Moment) :=
  joined b l && b.clause.target==.rent property && l.which.isNone &&
    ahead ⟨b.clause.q,b.clause.since,b.clause.lag,[l.notice]⟩ b.adequate t

theorem finished (b l k t) : endLease b l k t=true ↔
    b.clause.target=.rent k ∧ l.which=none ∧ Valid b l ∧ (effect l).through t=true := by
  by_cases v : Signed b l
  · cases w : l.which <;> simp [endLease,w,joined_iff,ahead_iff,singleton,Valid,v,elapsed b l v,and_assoc]
  · simp [endLease,joined_iff,v,Valid]




structure Pair where
  terms : Clause
  property : Key
  start : Moment
  rent : Nat
  useDays : Nat
  deriving Repr, DecidableEq

def release (b : Book) (l : Letter) (t : Moment) (p : Pair) :=
  (p.terms==b.clause) && endLease b l p.property t && (effect l).through p.start

def remaining (b : Book) (l : Letter) (t : Moment) (xs : List Pair) :=
  xs.filter (fun p => !release b l t p)

theorem entry (b l t xs p) : p∈remaining b l t xs ↔
    p∈xs ∧ ¬(p.terms=b.clause ∧ b.clause.target=.rent p.property ∧
      l.which=none ∧ Valid b l ∧ (effect l).through t=true ∧
      (effect l).through p.start=true) := by
  simp only [remaining,List.mem_filter,Bool.not_eq_true',release,←Bool.not_eq_true,
    Bool.and_eq_true,beq_iff_eq,finished,and_assoc]

theorem risk (b l k t) (h : endLease b l k t=true) :
    (b.clause.q.c.second.id,b.clause) ∈ b.signed ∧
    Unilateral.exercise .notAll b.clause.q [l.notice] b.clause.lag b.adequate t=true := by
  have z := ((finished ..).mp h).2.2.1
  refine ⟨z.1.2.2,?_⟩
  have ok := (Bool.and_eq_true ..).mp h
  exact uses ⟨b.clause.q,b.clause.since,b.clause.lag,[l.notice]⟩ _ _ ok.2



structure Protest where
  person : Person
  clause : Clause
  letter : Letter
  delivered : Moment
  deriving DecidableEq, Repr

def assumption (b : Book) (l : Letter) (k : Key) (u : Moment) (p : Protest) :=
  p.person==b.clause.q.c.second.id && p.clause==b.clause && p.letter==l &&
    l.notice.time.through p.delivered && p.delivered.through u && endLease b l k u

theorem reply (b l k u p) : assumption b l k u p=true ↔
    p.person=b.clause.q.c.second.id ∧ p.clause=b.clause ∧ p.letter=l ∧
    l.notice.time.through p.delivered=true ∧ p.delivered.through u=true ∧
    b.clause.target=.rent k ∧ l.which=none ∧ Valid b l ∧ (effect l).through u=true := by
  simp [assumption,finished,and_assoc]

theorem acceptedRisk (b l k u p) (h : assumption b l k u p=true) :
    (p.person,p.clause)∈b.signed ∧ endLease b l k u=true := by
  have e := ((Bool.and_eq_true ..).mp h).2
  have d := (reply ..).mp h
  rw [d.1,d.2.1]
  exact ⟨(risk _ _ _ _ e).1,e⟩

end Dogma.Conditions.Scope
