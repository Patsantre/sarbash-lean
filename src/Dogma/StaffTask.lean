import Dogma.ServiceWork




set_option autoImplicit false
namespace Dogma.Redress.Actors.Tasks
inductive Target where
  | perform (debt : Bond)
  | assist (job : Key)
  deriving Repr, DecidableEq

structure Job where
  employer : Person
  assigned : Person
  since : Moment
  untilTime : Option Moment
  target : Target
  deriving Repr, DecidableEq

inductive PersonKind where | human | company | unclear deriving DecidableEq, Repr
structure Register where
  kind : Person → PersonKind
  jobs : Key → Option Job

def valid (b : Bond) (t : Moment) (j : Job) :=
  j.employer==b.debtor && j.since.through t && j.untilTime.all (t.earlier ·)
def Valid (b : Bond) (t : Moment) (j : Job) :=
  j.employer=b.debtor ∧ j.since.through t=true ∧ ∀ d,j.untilTime=some d → t.earlier d=true
theorem current (b t j) : valid b t j=true ↔ Valid b t j := by
  cases e : j.untilTime <;> simp [valid,Valid,e,Option.all,and_assoc]

def leads (a : Register) (b : Bond) (t : Moment) (k : Key) : List Key → Bool
  | [] => (a.jobs k).any fun j => valid b t j && j.target==.perform b
  | l::ls => ((a.jobs k).any fun j => valid b t j && j.target==.assist l) &&
      leads a b t l ls

inductive Path (a : Register) (b : Bond) (t : Moment) : Key → List Key → Prop
  | direct {k j} : a.jobs k=some j → Valid b t j → j.target=.perform b → Path a b t k []
  | indirect {k j l ls} : a.jobs k=some j → Valid b t j → j.target=.assist l →
      Path a b t l ls → Path a b t k (l::ls)

theorem hasJob (o : Option Job) (f : Job → Bool) :
    o.any f=true ↔ ∃ j,o=some j ∧ f j=true := by
  cases o <;> simp [Option.any]

theorem trace (a b t k ls) : leads a b t k ls=true ↔ Path a b t k ls := by
  induction ls generalizing k with
  | nil =>
    simp [leads,hasJob,current]
    constructor
    · rintro ⟨j,h,u,x⟩
      exact .direct h u x
    intro w;cases w with | direct h u x => exact ⟨_,h,u,x⟩
  | cons l ls ih =>
    simp [leads,hasJob,current,ih]
    constructor
    · rintro ⟨⟨j,h,u,x⟩,p⟩
      exact .indirect h u x p
    intro w;cases w with | indirect h u x p => exact ⟨⟨_,h,u,x⟩,p⟩

theorem targetUnique (a b t k ls) (h : Path a b t k ls) (m : Bond) (ys : List Key)
    (w : Path a m t k ys) : b=m ∧ ls=ys := by
  induction h generalizing ys with
  | direct e _ z =>
    cases w with
    | direct g _ v => rw [e] at g;cases g;rw [z] at v;cases v;exact ⟨rfl,rfl⟩
    | indirect g _ v _ => rw [e] at g;cases g;rw [z] at v;contradiction
  | indirect e _ z _ ih =>
    cases w with
    | direct g _ v => rw [e] at g;cases g;rw [z] at v;contradiction
    | indirect g _ v p =>
      rw [e] at g;cases g;rw [z] at v;cases v
      obtain ⟨rfl,rfl⟩ := ih _ p
      exact ⟨rfl,rfl⟩

structure Step where
  actor : Person
  office : Actor.Employment
  job : Key
  help : List Key
  staff : Evidence
  atWork : Evidence
  deriving Repr, DecidableEq
abbrev Entry := Item Step

def paper (a : Register) (b : Bond) (e : Entry) :=
  let u := e.what
  a.kind u.actor==PersonKind.human && e.deal==b.deal &&
  EventKeys.distinct (u.job::u.help) &&
  (a.jobs u.job).any (fun j => j.assigned==u.actor) && leads a b e.time u.job u.help

def Document (a : Register) (b : Bond) (e : Entry) :=
  let u := e.what
  a.kind u.actor=.human ∧ e.deal=b.deal ∧
  EventKeys.Unique (u.job::u.help) ∧
  (∃ j,a.jobs u.job=some j ∧ j.assigned=u.actor) ∧ Path a b e.time u.job u.help

theorem job (a b e) : paper a b e=true ↔ Document a b e := by
  simp [paper,Document,hasJob,trace,EventKeys.distinct_iff,and_assoc]

theorem oneOrder (a b c e) (x : Document a b e) (y : Document a c e) : b=c :=
  (targetUnique _ _ _ _ _ x.2.2.2.2 c _ y.2.2.2.2).1
end Dogma.Redress.Actors.Tasks
