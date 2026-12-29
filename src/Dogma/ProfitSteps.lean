import Dogma.ProductionAccess



set_option autoImplicit false
namespace Dogma.Injury.Preparation

inductive Project where
  | plant (job : Production.Slot)
  | other (id : Key)
  deriving DecidableEq, Repr

inductive Kind where | measure | preparation deriving DecidableEq, Repr
inductive Effect where | supports | neutral | undermines deriving DecidableEq, Repr
structure Action where
  uid : Key
  debt : Bond
  project : Project
  person : Person
  kind : Kind
  occurred : Moment
  known : Moment
  aimed : Evidence
  deriving DecidableEq, Repr

structure Note where
  action : Action
  time : Moment
  effect : Effect
  reasons : List Key
  deriving DecidableEq, Repr

structure Case where
  debt : Bond
  project : Project
  untilTime : Moment
  cut : Moment
  actions : List Action
  complete : Evidence
  notes : List Note
  deriving DecidableEq

def inScope (f : Case) (a : Action) :=
  decide (a.debt=f.debt) && decide (a.project=f.project) && a.person==f.debt.creditor &&
    a.occurred.through f.untilTime && a.known.through f.cut

def Scope (f : Case) (a : Action) :=
  a ∈ f.actions ∧ a.debt=f.debt ∧ a.project=f.project ∧ a.person=f.debt.creditor ∧
    a.occurred.through f.untilTime=true ∧ a.known.through f.cut=true

def candidates (f : Case) := f.actions.filter (inScope f)
def active (f : Case) := (candidates f).filter (fun a => a.aimed==.yes)
def received (f : Case) := f.notes.filter (fun a => a.time.through f.cut)

theorem candidates_iff (f a) : a ∈ candidates f ↔ Scope f a := by
  simp [candidates,List.mem_filter,inScope,Scope,and_assoc]

theorem active_iff (f a) : a ∈ active f ↔ Scope f a ∧ a.aimed=.yes := by
  simp [active,List.mem_filter,candidates_iff]

theorem notes_iff (f n) : n ∈ received f ↔ n ∈ f.notes ∧ n.time.through f.cut=true := by
  simp [received,List.mem_filter]

def once : List Key → Bool
  | [] => true
  | x::xs => decide (x ∉ xs) && once xs

def Distinct : List Key → Prop
  | [] => True
  | x::xs => x ∉ xs ∧ Distinct xs

theorem once_iff (xs) : once xs=true ↔ Distinct xs := by
  induction xs with
  | nil => simp [once,Distinct]
  | cons x xs ih => simp [once,Distinct,ih]

def ready (f : Case) :=
  f.complete==.yes && f.untilTime.through f.cut &&
    once ((candidates f).map Action.uid) &&
    (candidates f).all (fun a => a.occurred.through a.known &&
      (a.aimed==.yes || a.aimed==.no))

def Known (f : Case) :=
  f.complete=.yes ∧ f.untilTime.through f.cut=true ∧
    Distinct ((candidates f).map Action.uid) ∧
    ∀ a, Scope f a → a.occurred.through a.known=true ∧
      (a.aimed=.yes ∨ a.aimed=.no)

theorem ready_iff (f) : ready f=true ↔ Known f := by
  simp [ready,Known,List.all_eq_true,once_iff,candidates_iff,and_assoc]

def review (f : Case) :=
  ready f && once ((received f).map fun n => n.action.uid) &&
    (active f).all (fun a => (received f).any fun n => decide (n.action=a)) &&
    (received f).all fun n => decide (n.action ∈ active f) &&
      n.action.known.through n.time && decide (n.reasons≠[])

def Reviewed (f : Case) :=
  Known f ∧ Distinct ((received f).map fun n => n.action.uid) ∧
  (∀ a, Scope f a ∧ a.aimed=.yes → ∃ n, (n ∈ f.notes ∧ n.time.through f.cut=true) ∧ n.action=a) ∧
  ∀ n, n ∈ f.notes ∧ n.time.through f.cut=true →
    (Scope f n.action ∧ n.action.aimed=.yes) ∧ n.action.known.through n.time=true ∧ n.reasons≠[]

theorem review_iff (f) : review f=true ↔ Reviewed f := by
  simp only [review,Reviewed,Bool.and_eq_true,ready_iff,once_iff,List.all_eq_true,
    List.any_eq_true,decide_eq_true_eq,active_iff,notes_iff,and_assoc]

theorem considers (f) (h : review f=true) (a) :
    (∃ n ∈ received f, n.action=a) ↔ Scope f a ∧ a.aimed=.yes := by
  obtain ⟨_,_,all,only⟩ := (review_iff f).mp h
  constructor
  · rintro ⟨n,m,rfl⟩
    exact (only n ((notes_iff ..).mp m)).1
  · intro k
    obtain ⟨n,m,t⟩ := all _ k
    exact ⟨n,(notes_iff ..).mpr m,t⟩

theorem omitted {f a} (h : Scope f a) (t : a.aimed=.yes)
    (missing : ∀ n ∈ received f, n.action≠a) : review f=false := by
  cases u : review f
  · rfl
  obtain ⟨n,k,q⟩ := (considers f u a).mpr ⟨h,t⟩
  exact False.elim (missing _ k q)
end Dogma.Injury.Preparation
