import Dogma.InjunctionCases
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Injury.Restraint.Decision.Incident

structure Sheet where
  signal : Signal
  loss : Redress.Loss
  known : Moment
  liability : Evidence
  deriving Repr, DecidableEq

structure Book where
  current : Signal
  acts : List Signal
  papers : List Sheet
  paid : List (Item Delivery)
  deriving Repr, DecidableEq

def registered (b : Book) (s : Signal) :=
  EventKeys.distinct (b.acts.map Signal.key) && decide (s ∈ b.acts)

def Present (b : Book) (s : Signal) :=
  EventKeys.Unique (b.acts.map Signal.key) ∧ s ∈ b.acts

theorem present_iff (b s) : registered b s=true ↔ Present b s := by
  simp [registered,Present,EventKeys.distinct_iff]

def indexed (b : Book) (a : Sheet) :=
  EventKeys.distinct (b.papers.map fun q => q.loss.id) &&
  decide (a ∈ b.papers) && registered b a.signal

def Filed (b : Book) (a : Sheet) :=
  EventKeys.Unique (b.papers.map fun q => q.loss.id) ∧ a ∈ b.papers ∧ Present b a.signal

theorem indexed_iff (b a) : indexed b a=true ↔ Filed b a := by
  simp [indexed,Filed,EventKeys.distinct_iff,present_iff,and_assoc]

theorem one {α : Type} (f : α → Key) (xs : List α)
    (h : EventKeys.Unique (xs.map f)) {a b : α} (p : a ∈ xs) (q : b ∈ xs)
    (e : f a=f b) : a=b := by
  induction xs with
  | nil => cases p
  | cons m xs ih =>
    rw [List.map_cons] at h
    cases h with
    | add k r =>
      rcases List.mem_cons.mp p with rfl|pm <;>
        rcases List.mem_cons.mp q with rfl|qm
      · rfl
      · exact False.elim (k (List.mem_map.mpr ⟨b,qm,e.symm⟩))
      · exact False.elim (k (List.mem_map.mpr ⟨a,pm,e⟩))
      · exact ih r pm qm

theorem oneLoss (b a d) (p : Filed b a) (q : Filed b d) (e : a.loss.id=d.loss.id) :
    a=d := one (fun z : Sheet => z.loss.id) _ p.1 p.2.1 q.2.1 e

theorem oneSignal (b a d) (p : Present b a) (q : Present b d) (e : a.key=d.key) :
    a=d := one Signal.key _ p.1 p.2 q.2 e

def act (a : Sheet) : Redress.Incident :=
  ⟨a.signal.belongs,a.signal.first,.forbidden⟩

def proof (x : Case) (a : Sheet) :=
  let s := a.signal
  valid x s && concerns x s && present x s s.first && s.occurred &&
    s.proved==.yes && s.known.through x.heard && a.loss.atTime.through a.known &&
    a.known.through x.heard && a.liability==.yes

def Breach (x : Case) (a : Sheet) :=
  let s := a.signal
  valid x s=true ∧ x.title.conduct=.abstain ∧ s.belongs=x.title ∧
    x.title.answer=s.about ∧ present x s s.first=true ∧ s.occurred=true ∧
    s.proved=.yes ∧ s.known.through x.heard=true ∧ a.loss.atTime.through a.known=true ∧
    a.known.through x.heard=true ∧ a.liability=.yes

theorem proof_iff (x a) : proof x a=true ↔ Breach x a := by
  simp [proof,Breach,concerns,exact_request,and_assoc]

end Dogma.Injury.Restraint.Decision.Incident
