import Dogma.OffsetOpinion
set_option autoImplicit false
namespace Dogma.Offset.Hearing.Opinion



structure Result where
  active : Option Nat
  passive : Option Nat
  net : Nat
  deriving Repr, DecidableEq

def statement (d : Record) (x : Facts) (t : Moment) (n : Nat) : Result :=
  ⟨if x.title && d.bornActive.through t then some (d.d.active.b.units-n) else none,
    if d.bornPassive.through t then some (d.d.passive.b.units-n) else none,n⟩

def read (v : Policy) (d : Record) (x : Facts) (t : Moment) :=
  statement d x t (debit v d x t)
def survey (v : Policy) (q : Inquiry) (ts : List Moment) :=
  (worlds q).map fun x => (x,ts.map (read v q.entry x))

def Justified (v : Policy) (d : Record) (x : Facts) (t : Moment) (y : Result) :=
  y=statement d x t y.net ∧
    ((Ground v d x t ∧ Portions.Spread d.d.active.b.units d.d.passive.b.units
        d.d.notice.what.amount y.net) ∨
     (y.net=0 ∧ (¬ Ground v d x t ∨ d.d.active.b.units=0 ∨ d.d.passive.b.units=0)))

theorem not_positive (n : Nat) : ¬0<n ↔ n=0 := by omega

theorem one (v d x t y) : read v d x t=y ↔ Justified v d x t y := by
  have zero : debit v d x t=0 ↔
      (¬ Ground v d x t ∨ d.d.active.b.units=0 ∨ d.d.passive.b.units=0) := by
    rw [← not_positive, effect]
    constructor
    · intro h
      by_cases k : Ground v d x t
      · have p : ¬ (0<d.d.active.b.units ∧ 0<d.d.passive.b.units) := fun z => h ⟨k,z⟩
        exact .inr (by omega)
      · exact .inl k
    · intro h k
      rcases h with no|no|no
      · exact no k.1
      · have := k.2.1; omega
      · have := k.2.2; omega
  unfold Justified
  rw [← amount,← zero]
  constructor
  · rintro rfl
    refine ⟨rfl,?_⟩
    by_cases h : debit v d x t=0
    · exact Or.inr ⟨h,h⟩
    · exact Or.inl ⟨rfl,Nat.pos_of_ne_zero h⟩
  · rintro ⟨same,h⟩
    have eq : debit v d x t=y.net := by
      rcases h with h|h
      · exact h.1
      · exact h.2.trans h.1.symm
    exact (congrArg (statement d x t) eq).trans same.symm

inductive Sequence (v : Policy) (d : Record) (x : Facts) : List Moment → List Result → Prop where
  | nil : Sequence v d x [] []
  | line {t y ts ys} (h : Justified v d x t y) (tail : Sequence v d x ts ys) :
      Sequence v d x (t::ts) (y::ys)

theorem history (v d x ts ys) :
    ts.map (read v d x)=ys ↔ Sequence v d x ts ys := by
  induction ts generalizing ys with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons t ts ih =>
    cases ys with
    | nil => constructor <;> intro bad <;> cases bad
    | cons y ys =>
      rw [List.map_cons,List.cons.injEq,one,ih]
      exact ⟨fun h => .line h.1 h.2,fun h => by cases h with | line a b => exact ⟨a,b⟩⟩

theorem answers (v q ts x ys) :
    (x,ys) ∈ survey v q ts ↔ Compatible q x ∧ Sequence v q.entry x ts ys := by
  simp [survey,List.mem_map,worlds_iff,← history]
  exact ⟨fun ⟨_,c,h,b⟩ => h ▸ And.intro c b,fun ⟨c,b⟩ => ⟨_,c,rfl,b⟩⟩

def objective (v : Policy) := {v with objection:=ErrorRule.actual}
def reliance (v : Policy) := {v with objection:=ErrorRule.justifiedBelief}

theorem contrast (v d x t) :
    debit (reliance v) d x t = if x.reasonable then 0 else debit (objective v) d x t := by
  unfold debit
  simp only [hearing]
  cases e : x.reasonable <;> simp [threshold,file,reliance,objective,e,point,adjusted]

theorem difference (v d x t) :
    read (objective v) d x t ≠ read (reliance v) d x t ↔
      x.reasonable=true ∧ Ground (objective v) d x t ∧
        0<d.d.active.b.units ∧ 0<d.d.passive.b.units := by
  rw [← effect]
  unfold read
  rw [contrast]
  cases x.reasonable
  · simp
  · simp only [if_true,true_and]
    constructor
    · intro ne
      exact Nat.pos_of_ne_zero (fun e => ne (congrArg (statement d x t) e))
    · intro k same
      exact (Nat.ne_of_gt k) (congrArg Result.net same)

theorem missing (v d x t) (absent : x.title=false) (born : d.bornPassive.through t=true) :
    read v d x t=⟨none,some d.d.passive.b.units,0⟩ := by
  have k : debit v d x t=0 := by
    rw [← not_positive,effect]
    simp [Ground,absent]
  simp [read,k,statement,born,absent]

theorem existing (v d x t) (exists_ : x.title=true) (bar : x.obstacle=true)
    (a : d.bornActive.through t=true) (b : d.bornPassive.through t=true) :
    read v d x t=⟨some d.d.active.b.units,some d.d.passive.b.units,0⟩ := by
  have k : debit v d x t=0 := by
    rw [← not_positive,effect]
    simp [Ground,bar]
  simp [read,k,statement,exists_,a,b]

end Dogma.Offset.Hearing.Opinion
