import Dogma.RiskTerms



set_option autoImplicit false
namespace Dogma.Indemnify.Causes
structure Row where
  loss : Loss
  fromBreach : Evidence
  deriving Repr, DecidableEq
structure Groups where
  covered : List Loss
  rejected : List Loss
  deriving Repr, DecidableEq
def place (x : Loss) (byBreach : Bool) (g : Groups) :=
  if byBreach then {g with rejected:=x::g.rejected} else {g with covered:=x::g.covered}

def variants : List Row → List Groups
  | [] => [⟨[],[]⟩]
  | x::xs => x.fromBreach.options.bind fun b => (variants xs).map (place x.loss b)

inductive Allocation : List Row → Groups → Prop
  | empty : Allocation [] ⟨[],[]⟩
  | add {x : Row} {xs b g} : x.fromBreach.allows b=true → Allocation xs g →
      Allocation (x::xs) (place x.loss b g)

theorem every (xs g) : g ∈ variants xs ↔ Allocation xs g := by
  induction xs generalizing g with
  | nil =>
    simp [variants]
    exact ⟨fun e => e.symm ▸ Allocation.empty,fun h => by cases h;rfl⟩
  | cons x xs ih =>
    simp only [variants,Joint.collect,List.mem_map,Evidence.option_iff,ih]
    constructor
    · rintro ⟨b,h,u,k,rfl⟩
      exact .add h k
    intro e
    cases e with
    | @add _ _ b a h k => exact ⟨b,h,a,k,rfl⟩

def losses (xs : List Row) := xs.map Row.loss

theorem accounted (xs g) (p : Allocation xs g) (l : Loss) :
    l ∈ losses xs ↔ l ∈ g.covered ∨ l ∈ g.rejected := by
  induction p with
  | empty => simp [losses]
  | @add x xs b g _ _ ih =>
    change (l ∈ x.loss::losses xs) ↔ _
    cases b <;> simp only [List.mem_cons,ih,place,if_true,Bool.false_eq_true,if_false]
    all_goals simp [or_assoc,or_left_comm,or_comm]

theorem separate (xs g) (p : Allocation xs g)
    (u : Many.Distinct ((losses xs).map Loss.unit))
    (a b : Loss) (r : a ∈ g.covered) (s : b ∈ g.rejected) : a.unit≠b.unit := by
  induction p with
  | empty => cases r
  | @add x xs e g h k ih =>
    change Many.Distinct (x.loss.unit::(losses xs).map Loss.unit) at u
    cases u with
    | cons n j =>
      cases e
      · rcases List.mem_cons.mp r with rfl|m
        · intro f
          exact n (List.mem_map.mpr ⟨b,(accounted _ _ k b).mpr (.inr s),f.symm⟩)
        exact ih j m s
      rcases List.mem_cons.mp s with rfl|m
      · intro f
        exact n (List.mem_map.mpr ⟨a,(accounted _ _ k a).mpr (.inl r),f⟩)
      exact ih j r m

structure File where
  terms : Agreement
  base : Bond
  event : Incident
  report : Dossier.Report
  rows : List Row
  window : Window
  extra : Option Measure.Supplement
  deriving Repr, DecidableEq



def accepted (f : File) :=
  Dossier.stated f.terms f.base f.event f.window f.report &&
  Dossier.identifies f.terms f.report.fact==Evidence.yes &&
  occurs .both .included f.terms f.event f.window.cut &&
  verified f.window f.event (losses f.rows) &&
  (losses f.rows).all fun l =>
    matching f.window.attribution f.terms f.event l && mature f.window.cut f.window.extending l

def value (v : Measure.Ceiling) (f : File) (g : Groups) :=
  Measure.quote v f.terms f.extra (total .afterReturns g.covered) true
def assess (v : Measure.Ceiling) (f : File) :=
  if accepted f then (variants f.rows).map fun g => (g,value v f g) else []

theorem complete (v f g n) : (g,n) ∈ assess v f ↔
    accepted f=true ∧ Allocation f.rows g ∧ value v f g=n := by
  cases h : accepted f <;> simp [assess,h,every]
  constructor
  · rintro ⟨_,p,rfl,rfl⟩
    exact ⟨p,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨g,p,rfl,rfl⟩

theorem pay (v f g n) :
    (g,some n) ∈ assess v f ↔ accepted f=true ∧ Allocation f.rows g ∧
      ∃ m, Measure.methodOf v f.terms f.extra=some m ∧
        Measure.applyTo m (total .afterReturns g.covered)=some n := by
  simp [complete,value,Measure.agreed]
theorem noDouble (v f g n) (h : (g,n) ∈ assess v f)
    (a b : Loss) (r : a ∈ g.covered) (s : b ∈ g.rejected) : a.unit≠b.unit := by
  obtain ⟨p,j,_⟩ := (complete ..).mp h
  simp only [accepted,Bool.and_eq_true,strength,and_assoc] at p
  exact separate f.rows g j p.2.2.2.2.2.1 a b r s
end Dogma.Indemnify.Causes
