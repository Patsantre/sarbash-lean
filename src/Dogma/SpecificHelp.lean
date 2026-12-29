import Dogma.ParticularConduct


set_option autoImplicit false
namespace Dogma.Faith.Help

structure Meter where
  first : Nat
  second : Nat
  third : Nat
  recent : Nat
  tolerance : Nat
  increase : Nat
  doubt : Bool
  deriving Repr, DecidableEq

def close (m : Meter) (v : Nat) :=
  decide (v ≤ m.first + m.tolerance ∧ m.first ≤ v + m.tolerance)
def stable (m : Meter) := close m m.second && close m m.third
def leap (m : Meter) :=
  decide (0<m.increase ∧ m.first+m.increase ≤ m.recent ∧
    m.second+m.increase ≤ m.recent ∧ m.third+m.increase ≤ m.recent)

inductive Need where
  | service (m : Meter)
  | factory (professional knowsGoal knowsProblem : Bool)
  | rental (lease access asked necessary : Bool)
  deriving Repr, DecidableEq

def occasion : Need → Scene
  | .service m => .traffic (stable m) (leap m) m.doubt
  | .factory a b c => .crane a b c
  | .rental a b c d => .boiler (a && b) c d

theorem traffic_iff (m : Meter) : Fits (occasion (.service m)) ↔
    (m.second ≤ m.first+m.tolerance ∧ m.first ≤ m.second+m.tolerance) ∧
    (m.third ≤ m.first+m.tolerance ∧ m.first ≤ m.third+m.tolerance) ∧
    0<m.increase ∧ m.first+m.increase ≤ m.recent ∧ m.second+m.increase ≤ m.recent ∧
    m.third+m.increase ≤ m.recent ∧ m.doubt=true := by
  simp [occasion,Fits,stable,close,leap,and_assoc]

structure Problem where
  byWhom : Person
  forWhom : Person
  object : Key
  matter : Need
  deriving Repr, DecidableEq

structure Reply where
  origin : Key
  object : Key
  conduct : Conduct
  suitable : Bool
  deriving Repr, DecidableEq

structure Dossier where
  pair : Participation
  start : Item Problem
  last : Moment
  reports : List (Item Reply)
  full : Bool
  deriving Repr, DecidableEq

def prior (d : Dossier) := d.reports.filter fun a => a.time.through d.last

def ready (d : Dossier) :=
  d.pair.field==.obligation && d.pair.deal==d.start.deal &&
    d.start.time.through d.last &&
    reciprocal d.pair d.start.what.byWhom d.start.what.forWhom &&
    Trace.ordered (prior d) &&
    (prior d).all (fun a => a.uid != d.start.uid && a.time != d.start.time)

def due (d : Dossier) (r : Reading) :=
  let p := d.start.what
  let i := detail (occasion p.matter)
  facts (occasion p.matter) && duty d.pair r i.stage p.byWhom p.forWhom i.standard

def covers (q : Item Problem) (a : Item Reply) :=
  a.deal==q.deal && a.what.origin==q.uid && a.what.object==q.what.object &&
    a.what.conduct.actor==q.what.byWhom && a.what.conduct.forWhom==q.what.forWhom &&
    a.what.conduct.act==(detail (occasion q.what.matter)).act &&
    q.time.earlier a.time && a.what.suitable

def Shown (d : Dossier) :=
  ∃ a ∈ d.reports, a.time.through d.last=true ∧ a.deal=d.start.deal ∧
    a.what.origin=d.start.uid ∧ a.what.object=d.start.what.object ∧
    a.what.conduct.actor=d.start.what.byWhom ∧ a.what.conduct.forWhom=d.start.what.forWhom ∧
    a.what.conduct.act=(detail (occasion d.start.what.matter)).act ∧
    d.start.time.earlier a.time=true ∧ a.what.suitable=true

theorem named_iff (d : Dossier) :
    (prior d).any (covers d.start)=true ↔ Shown d := by
  simp [prior,Shown,covers,List.any_eq_true,List.mem_filter,and_assoc]

theorem reciprocal_standard (d : Dossier) (r : Reading) :
    due d r=true ↔ Fits (occasion d.start.what.matter) ∧
      duty d.pair r .performing d.start.what.forWhom d.start.what.byWhom
        (detail (occasion d.start.what.matter)).standard=true := by
  simp only [due,Bool.and_eq_true,facts_iff]
  rw [in_both_directions]
  cases d.start.what.matter <;> rfl



inductive Answer where
  | outside | shown | openRecord | unshown
  deriving Repr, DecidableEq

def answer (d : Dossier) (r : Reading) : Option Answer :=
  if !ready d then none
  else if !due d r then some .outside
  else if (prior d).any (covers d.start) then some .shown
  else if d.full then some .unshown else some .openRecord

theorem answer_iff (d r) :
    (answer d r=some .shown ↔ ready d=true ∧ due d r=true ∧ Shown d) ∧
    (answer d r=some .unshown ↔ ready d=true ∧ due d r=true ∧ ¬Shown d ∧ d.full=true) ∧
    (answer d r=some .openRecord ↔ ready d=true ∧ due d r=true ∧ ¬Shown d ∧ d.full=false) := by
  simp only [←named_iff]
  cases s : ready d <;> cases u : due d r <;> cases m : (prior d).any (covers d.start) <;>
    cases v : d.full <;> simp [answer,s,u,m,v]
end Dogma.Faith.Help
