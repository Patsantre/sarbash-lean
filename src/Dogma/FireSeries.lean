import Dogma.FaultFire
import Dogma.EventKeys


set_option autoImplicit false
namespace Dogma.Redress.Fault.Fire
structure Dossier where
  accident : Accident
  link : Link
  deriving DecidableEq, Repr

def avail (a : File) (t : Moment) (xs : List Dossier) :=
  xs.filter fun d => d.link.report.stated.through (record a.close t)

def code (a : File) (t : Moment) (d : Dossier) :=
  examine a.breach d.accident (record a.close t) (some d.link)

def identity (xs : List Dossier) :=
  xs.map (·.accident.id) ++ xs.map (·.link.source.id)

def checked (a : File) (t : Moment) (xs : List Dossier) :=
  a.events.isEmpty && EventKeys.distinct (identity (avail a t xs)) &&
    (avail a t xs).all fun d => code a t d != .broken && code a t d != .conflict

def entries (a : File) (t : Moment) (xs : List Dossier) :=
  (xs.filter (fun d => code a t d == .assess)).map fun d => event d.accident d.link

theorem entry (a t xs e) :
    e ∈ entries a t xs ↔ ∃ d ∈ xs, d.link.report.stated.through (record a.close t)=true ∧
      Related a.breach d.accident d.link ∧ candidate d.link.source.origin=true ∧
      (∀ x ∈ inputs d.link, x=.yes) ∧ event d.accident d.link=e := by
  simp [entries,List.mem_map,List.mem_filter,code,grounds,and_assoc]



def pick (p : Event → Bool) : List Event → List Event
  | [] => []
  | e::es => if p e then [e] else pick p es

theorem preserves (p es) : (pick p es).any p=es.any p := by
  induction es with
  | nil => rfl
  | cons e es ih => cases u : p e <;> simp [pick,u,ih]

theorem singleton (p es) :
    pick p es=[] ∨ ∃ e ∈ es, p e=true ∧ pick p es=[e] := by
  induction es with
  | nil => exact .inl rfl
  | cons e es ih =>
    cases u : p e
    · rw [pick,if_neg (by simp [u])]
      rcases ih with h|⟨f,m,a,j⟩
      · exact .inl h
      · exact .inr ⟨f,List.mem_cons_of_mem _ m,a,j⟩
    · exact .inr ⟨e,List.mem_cons_self ..,u,by simp [pick,u]⟩

def ready (v : Strength) (a : File) (t : Moment) (xs : List Dossier) :=
  checked a t xs && !(entries a t xs).any (defective a.breach (record a.close t) v)

def project (v : Strength) (a : File) (t : Moment) (xs : List Dossier) :=
  {a with events:=pick (force v a.breach (record a.close t)) (entries a t xs)}

def series (v : Strength) (a : File) (t : Moment) (xs : List Dossier) :=
  if ready v a t xs then some (resolve .business v (project v a t xs) t) else none

theorem prepared (v a t xs) : ready v a t xs=true ↔
    a.events=[] ∧ EventKeys.Unique (identity (avail a t xs)) ∧
    (∀ d ∈ avail a t xs, code a t d≠.broken ∧ code a t d≠.conflict) ∧
    (entries a t xs).any (defective a.breach (record a.close t) v)=false := by
  have em : a.events.isEmpty=true ↔ a.events=[] := by cases a.events <;> simp [List.isEmpty]
  simp [ready,checked,em,EventKeys.distinct_iff,List.all_eq_true,and_assoc]

theorem compact (v a t xs) (ok : ready v a t xs=true) :
    invalidRecord (project v a t xs) t=invalidRecord a t ∧
    (project v a t xs).events.any (defective a.breach (record a.close t) v)=false := by
  obtain ⟨nil,_,_,good⟩ := (prepared ..).mp ok
  unfold project
  rcases singleton (force v a.breach (record a.close t)) (entries a t xs) with h|⟨e,m,_,h⟩
  · simp [h,invalidRecord,attributed,nil,obstacleRows,aliases]
  · have no : defective a.breach (record a.close t) v e=false := by
      cases c : defective a.breach (record a.close t) v e with
      | false => rfl
      | true =>
        have yes := (List.any_eq_true ..).mpr ⟨e,m,c⟩
        rw [good] at yes
        contradiction
    cases k : inIssue a.breach (record a.close t) e <;>
      simp [h,invalidRecord,attributed,nil,no,obstacleRows,k,aliases]

end Dogma.Redress.Fault.Fire
