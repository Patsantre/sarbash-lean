import Dogma.Quality
import Dogma.AmountBridge




set_option autoImplicit false
namespace Dogma.Accepted

inductive TypeOfSum where | penalty | damages
  deriving Repr, DecidableEq
structure Sum where
  name : TypeOfSum
  debt : Key
  payer : Person
  recipient : Person
  fullAmount : Nat
  paid : Nat
  deriving Repr, DecidableEq

structure Decision where
  byWhom : Person
  debt : Key
  forEvent : Key
  finalReceipt : Evidence
  deriving Repr, DecidableEq

structure File where
  order : Quality.Order
  goods : Quality.Event
  faulty : Bool
  decision : Item Decision
  awards : List (Item Sum)
  otherGround : Bool
  deriving Repr, DecidableEq

def entered (f : File) (cut : Moment) :=
  let b := f.order.claim
  let d := f.decision
  let a := f.goods.act
  b.direct a && a.what.units == b.units && f.goods.received && d.deal == b.deal &&
    d.what.debt == b.key && d.what.byWhom == b.creditor && d.what.forEvent == a.uid &&
    d.uid != a.uid && a.time.earlier d.time && d.time.through cut &&
    Trace.ordered f.awards &&
    f.awards.all (fun w => w.uid != d.uid && w.uid != a.uid &&
      w.time != a.time && w.time != d.time)

def Frame (f : File) (cut : Moment) :=
  let b := f.order.claim
  let d := f.decision
  let a := f.goods.act
  Qualifies b a ∧ a.what.units = b.units ∧ f.goods.received = true ∧ d.deal = b.deal ∧
    d.what.debt = b.key ∧ d.what.byWhom = b.creditor ∧ d.what.forEvent = a.uid ∧
    d.uid ≠ a.uid ∧ a.time.earlier d.time = true ∧ d.time.through cut = true ∧
    Trace.Admissible f.awards ∧
    ∀ w ∈ f.awards, w.uid ≠ d.uid ∧ w.uid ≠ a.uid ∧ w.time ≠ a.time ∧ w.time ≠ d.time

theorem entered_iff (f : File) (t : Moment) : entered f t = true ↔ Frame f t := by
  simp [entered,Frame,direct_iff,List.all_eq_true,Trace.ordered_iff,and_assoc]




def relevant (f : File) (t : Moment) (e : Item Sum) :=
  let b := f.order.claim
  e.deal == b.deal && e.what.debt == b.key && e.what.payer == b.debtor &&
    e.what.recipient == b.creditor && f.goods.act.time.earlier e.time && e.time.through t

def entries (f : File) (t : Moment) := f.awards.filter (relevant f t)
def parts (f : File) (t : Moment) (k : TypeOfSum) :=
  (entries f t).filter (fun e => e.what.name == k)

theorem part_iff (f t k e) : e ∈ parts f t k ↔
    e ∈ f.awards ∧ e.deal = f.order.claim.deal ∧ e.what.debt = f.order.claim.key ∧
    e.what.payer = f.order.claim.debtor ∧ e.what.recipient = f.order.claim.creditor ∧
    f.goods.act.time.earlier e.time = true ∧ e.time.through t = true ∧ e.what.name = k := by
  simp [parts,entries,relevant,List.mem_filter,and_assoc]

def total : List (Item Sum) → Nat
  | [] => 0
  | e :: es => e.what.paid + total es

def assessed : List (Item Sum) → Nat
  | [] => 0
  | e :: _ => e.what.fullAmount

def agrees (es : List (Item Sum)) :=
  es.all fun e => e.what.fullAmount == assessed es && decide (0 < e.what.fullAmount)

def met (f : File) (t : Moment) (k : TypeOfSum) :=
  let es := parts f t k
  Trace.ordered f.awards && agrees es && decide (0 < assessed es) &&
    decide (assessed es ≤ total es)

def Paid (f : File) (t : Moment) (k : TypeOfSum) :=
  let es := parts f t k
  Trace.Admissible f.awards ∧ ∃ e ∈ es, 0 < e.what.fullAmount ∧
    (∀ w ∈ es, w.what.fullAmount=e.what.fullAmount) ∧ e.what.fullAmount ≤ total es

theorem met_iff (f : File) (t : Moment) (k : TypeOfSum) : met f t k = true ↔ Paid f t k := by
  simp only [met,Paid,Bool.and_eq_true,Trace.ordered_iff,decide_eq_true_eq,and_assoc]
  cases parts f t k with
  | nil => simp [assessed]
  | cons a es =>
    simp only [agrees,List.all_eq_true,assessed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨o,g,u,v⟩
      exact ⟨o,a,by simp,u,fun w m => (g w m).1,v⟩
    · rintro ⟨o,e,_,u,g,v⟩
      rw [← g a (by simp)] at u v
      exact ⟨o,fun w m => ⟨(g w m).trans (g a (by simp)).symm, by rwa [g w m,← g a (by simp)]⟩,u,v⟩

def bothBefore (f : File) :=
  met f f.decision.time .penalty && met f f.decision.time .damages

theorem both_iff (f : File) : bothBefore f = true ↔
    Paid f f.decision.time .penalty ∧ Paid f f.decision.time .damages := by
  simp only [bothBefore,Bool.and_eq_true,met_iff]

def Proper (f : File) :=
  Quality.Exact .alternative f.order f.goods ∧ f.goods.received = true ∧ f.faulty = false

def conforms (f : File) :=
  (Quality.inspect .alternative f.order f.goods).finished && !f.faulty

theorem conforms_iff (f : File) : conforms f = true ↔ Proper f := by
  simp [conforms,Proper,Quality.complete_iff,and_assoc]

inductive View where | quotation | acceptance | qualitySurvives
  deriving Repr, DecidableEq
inductive State where | ended | remains | noConclusion
  deriving Repr, DecidableEq
structure Result where
  original : State
  late : Bool
  qualityIssue : Bool
  paidBoth : Bool
  finalReceipt : Bool
  deriving Repr, DecidableEq

def late (f : File) := f.order.due.earlier f.goods.act.time

def classify (v : View) (f : File) (yes : Bool) :=
  if f.otherGround then State.noConclusion
  else if yes && conforms f then .ended
  else if v == .quotation then .noConclusion
  else if !yes then .remains
  else if f.faulty && v == .qualitySurvives then
    if bothBefore f then .remains else .noConclusion
  else .ended

def consequence (v : View) (f : File) (yes : Bool) :=
  Result.mk (classify v f yes) (late f) f.faulty (bothBefore f) yes

def answers (v : View) (f : File) (t : Moment) :=
  if entered f t then f.decision.what.finalReceipt.options.map (consequence v f) else []

def Ended (v : View) (f : File) (yes : Bool) :=
  f.otherGround = false ∧ yes = true ∧
    (Proper f ∨ v = .acceptance ∨ (v = .qualitySurvives ∧ f.faulty = false))

def Survives (v : View) (f : File) (yes : Bool) :=
  f.otherGround = false ∧
    ((yes = false ∧ v ≠ .quotation) ∨
      (v = .qualitySurvives ∧ f.faulty = true ∧
        Paid f f.decision.time .penalty ∧ Paid f f.decision.time .damages))

theorem end_iff (v : View) (f : File) (yes : Bool) :
    classify v f yes = .ended ↔ Ended v f yes := by
  simp only [classify,Ended,← conforms_iff]
  cases v <;> cases yes <;> cases f.otherGround <;> cases f.faulty <;>
    cases conforms f <;> cases bothBefore f <;> decide

theorem remains_iff (v : View) (f : File) (yes : Bool) :
    classify v f yes = .remains ↔ Survives v f yes := by
  simp only [classify,Survives,← both_iff]
  by_cases bad : f.faulty = true
  · have g : conforms f = false := by simp [conforms,bad]
    simp only [g,bad]
    cases v <;> cases yes <;> cases f.otherGround <;> cases bothBefore f <;> decide
  · have good : f.faulty = false := Bool.eq_false_iff.mpr bad
    simp only [good]
    cases v <;> cases yes <;> cases f.otherGround <;> cases conforms f <;>
      cases bothBefore f <;> decide

def Lawful (v : View) (f : File) (t : Moment) (z : Result) :=
  Frame f t ∧ f.decision.what.finalReceipt.allows z.finalReceipt = true ∧
  (z.original = .ended ↔ Ended v f z.finalReceipt) ∧
  (z.original = .remains ↔ Survives v f z.finalReceipt) ∧
  z.late = f.order.due.earlier f.goods.act.time ∧ z.qualityIssue = f.faulty ∧
  (z.paidBoth = true ↔ Paid f f.decision.time .penalty ∧ Paid f f.decision.time .damages)

theorem answer_iff (v : View) (f : File) (t : Moment) (z : Result) :
    z ∈ answers v f t ↔ Lawful v f t z := by
  simp only [Lawful,← end_iff,← remains_iff,← both_iff]
  unfold answers
  split
  · next h =>
    rw [List.mem_map]
    constructor
    · rintro ⟨y,u,rfl⟩
      exact ⟨(entered_iff _ _).mp h,(Evidence.option_iff _ _).mp u,Iff.rfl,Iff.rfl,rfl,rfl,Iff.rfl⟩
    · rcases z with ⟨o,l,q,p,a⟩
      dsimp only
      rintro ⟨_,u,e,s,w,k,b⟩
      have same : o = classify v f a := by
        cases o <;> cases c : classify v f a <;> simp_all
      have sameB : p = bothBefore f := by
        cases p <;> cases c : bothBefore f <;> simp_all
      exact ⟨a,(Evidence.option_iff _ _).mpr u,by simp [consequence,late,same,sameB,w,k]⟩
  · next h => simp [← entered_iff,h]

theorem exclusive (v : View) (f : File) (y : Bool) :
    ¬(Ended v f y ∧ Survives v f y) := by
  rw [← end_iff,← remains_iff]
  rintro ⟨e,g⟩
  rw [e] at g
  cases g

end Dogma.Accepted
