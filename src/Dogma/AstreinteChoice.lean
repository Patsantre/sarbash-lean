import Dogma.Astreinte
import Dogma.CompetingCreditors



set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice

inductive Scale where | single | perDay deriving Repr, DecidableEq

structure Case where
  suit : Suit
  number : Key
  date : Moment
  inKind : Bool
  motion : Option Motion
  route : Route
  unit : Key
  start : Nat
  scale : Scale
  deriving Repr,DecidableEq

structure Gain where
  schedule : Scale
  unit : Key
  start : Nat
  value : Nat
  deriving Repr,DecidableEq

structure Rating where
  fair : Bool
  proportionate : Bool
  excludesProfit : Bool
  deriving Repr,DecidableEq


structure File where
  case : Case
  gain : Gain
  valuation : Case → Nat → Rating

def candidate (x : File) (n : Nat) : Judgment :=
  let f := x.case
  let a := x.valuation f n
  ⟨f.suit,f.number,f.date,f.inKind,f.motion,f.route,a.fair,a.proportionate,a.excludesProfit,
    n,x.gain.value,f.start,decide (0<n),f.unit⟩

def comparable (x : File) :=
  x.gain.unit==x.case.unit && x.gain.schedule==x.case.scale && x.gain.start==x.case.start

def intact (p : Policy) (x : File) := ordered p (candidate x 0)



def allowed (p : Policy) (c : Criterion) (x : File) (n : Nat) :=
  intact p x && (n==0 ||
    (x.case.date.through ⟨x.case.start,0⟩ && (c==Criterion.principles || comparable x) && authorized p c (candidate x n)))

def JudgmentExists (p : Policy) (f : Case) :=
  f.suit.obligation.debtor≠f.suit.obligation.creditor ∧ f.suit.obligation.key≠f.number ∧
  0<f.suit.obligation.units ∧ Eligible p f.suit f.date ∧ f.inKind=true

def Values (x : File) (n : Nat) :=
  let a := x.valuation x.case n
  a.fair=true ∧ a.proportionate=true ∧ a.excludesProfit=true

def Applies (f : Case) :=
  (∃ m, f.motion=some m ∧ m.who=f.suit.obligation.creditor ∧
    m.duty=f.suit.obligation.key ∧ m.caseId=f.number ∧ m.lodged.through f.date=true) ∧
  f.route=.creditor f.suit.obligation.creditor ∧ f.date.day≤f.start ∧ f.date.through ⟨f.start,0⟩=true

def Permitted (p : Policy) (c : Criterion) (x : File) (n : Nat) :=
  JudgmentExists p x.case ∧
  (n=0 ∨ 0<n ∧ Applies x.case ∧ Values x n ∧
    (c=.principles ∨ x.gain.unit=x.case.unit ∧ x.gain.schedule=x.case.scale ∧
      x.gain.start=x.case.start ∧ x.gain.value<n))

theorem existing (p x) : intact p x=true ↔ JudgmentExists p x.case := by
  simp [intact,ordered,candidate,JudgmentExists,admits_iff,and_assoc]

theorem text (p c x n) : allowed p c x n=true ↔ Permitted p c x n := by
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,existing,authorized_iff,
    Permitted,comparable,Authorized,candidate,Values,Applies]
  apply and_congr_right
  intro h
  obtain ⟨d,e,k,a,b⟩ := h
  cases c <;> simp [d,e,k,a,b,and_assoc,and_left_comm,and_comm]

def list (p c x max) := (throughZero max).filter (allowed p c x)

theorem options (p c x max n) : n ∈ list p c x max ↔ n≤max ∧ Permitted p c x n := by
  simp [list,List.mem_filter,throughZero_iff,text]

theorem unbounded (p c x n) : (∃ max,n ∈ list p c x max) ↔ Permitted p c x n := by
  simp only [options]
  exact ⟨fun ⟨_,_,e⟩ => e,fun h => ⟨n,Nat.le_refl _,h⟩⟩

theorem mayDecline (p c x max n) (h : n ∈ list p c x max) : 0 ∈ list p c x max :=
  (options ..).mpr ⟨Nat.zero_le _,((options ..).mp h).2.1,.inl rfl⟩

theorem noRequest (p c x n) (a : x.case.motion=none) (ok : JudgmentExists p x.case) :
    allowed p c x n=true ↔ n=0 := by
  simp [text,Permitted,ok,Applies,a]

theorem guideline (p x n) (h : 0<n) :
    allowed p .exceeds x n=true ↔
      allowed p .principles x n=true ∧ comparable x=true ∧ x.gain.value<n := by
  simp [text,Permitted,h,Nat.ne_of_gt h,comparable,and_assoc]


def rows (p : Policy) (xs : List File) (k : Nat) :=
  (xs.filter (fun x => intact p x && comparable x)).map fun x => (list p .principles x k,list p .exceeds x k)

theorem same (p xs k a b) : (a,b) ∈ rows p xs k ↔
    ∃ x ∈ xs, JudgmentExists p x.case ∧ comparable x=true ∧ list p .principles x k=a ∧ list p .exceeds x k=b := by
  simp [rows,List.mem_map,List.mem_filter,existing,and_assoc]

inductive Result where
  | badTerm
  | noOrder
  | incomparable
  | eligible (yes : Bool)
  deriving Repr,DecidableEq

def test (p : Policy) (c : Criterion) (x : File) (n : Nat) :=
  if 0<n ∧ x.case.date.through ⟨x.case.start,0⟩=false then Result.badTerm
  else if !intact p x then Result.noOrder
  else if c=.exceeds ∧ 0<n ∧ allowed p .principles x n=true ∧ comparable x=false then
    .incomparable
  else .eligible (allowed p c x n)

theorem missing (p c x n) : test p c x n=.incomparable ↔
    c=.exceeds ∧ 0<n ∧ Permitted p .principles x n ∧ comparable x=false := by
  by_cases f : 0<n ∧ x.case.date.through ⟨x.case.start,0⟩=false
  · simp [test,f,Permitted,Applies,Nat.ne_of_gt f.1,f.2]
  · cases h : intact p x
    · have g : ¬ JudgmentExists p x.case := by simp [←existing,h]
      simp [test,h,Permitted,g,f]
    · simp only [test,if_neg f,h,Bool.not_true,Bool.false_eq_true,if_false]
      simp [text]

theorem yes (p c x n) : test p c x n=.eligible true ↔ Permitted p c x n := by
  by_cases f : 0<n ∧ x.case.date.through ⟨x.case.start,0⟩=false
  · simp [test,f,Permitted,Applies,Nat.ne_of_gt f.1,f.2]
  cases h : intact p x
  · have g : ¬ JudgmentExists p x.case := by simp [←existing,h]
    simp only [test,if_neg f,h]
    simp [Permitted,g]
  · simp only [test,if_neg f,h,Bool.not_true,Bool.false_eq_true,if_false]
    split
    · next k =>
      obtain ⟨rfl,j,_,e⟩ := k
      simp [←text,guideline _ _ _ j,e]
    · simp [text]

def opinion (p c) (xs : List File) (n : Nat) := Evidence.conclude
  (xs.filter (intact p))
  (fun x => allowed p c x n)

theorem optionsOf (p c xs n b) : (opinion p c xs n).allows b=true ↔
    ∃ x ∈ xs, JudgmentExists p x.case ∧
      allowed p c x n=b := by
  simp [opinion,Evidence.conclude_iff,List.mem_filter,existing,and_assoc]

def assess (p c) (xs : List File) (n : Nat) :=
  if xs.any (fun x => test p c x n==Result.incomparable) then none else some (opinion p c xs n)

theorem assessed (p c xs n e) : assess p c xs n=some e ↔
    (∀ x∈xs,test p c x n≠Result.incomparable) ∧ opinion p c xs n=e := by
  simp [assess,List.any_eq_true]
  split <;> simp_all
  rename_i h
  obtain ⟨x,m,b⟩ := h
  exact fun a => (a x m b).elim

end Dogma.Redress.Nature.Choice
