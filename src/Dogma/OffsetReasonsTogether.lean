import Dogma.OffsetAuthorList
set_option autoImplicit false
namespace Dogma.Offset.Register.Audit.Dates.Roles.Outlook
open Veto (Kind)



abbrev More := Key → List Kind
def matters (s : Source) (k : Kind) :=
  k≠.other ∧ s≠.withoutSocial ∧ (s=.shortList → k≠.life)

def causes (s : Source) (w : Ban.Common) (more : More) (i : Key) :=
  (w.kind i :: more i).filter fun k => named s k != .other
def combined (s : Source) (w : Ban.Common) (more : More) :=
  {w with kind:=fun i => (causes s w more i).headD .other}

theorem reasons (s w more i k) :
    k ∈ causes s w more i ↔ (k=w.kind i ∨ k∈more i) ∧ matters s k := by
  rw [causes,List.mem_filter,List.mem_cons]
  cases s <;> cases k <;> simp [matters,named]

theorem clear (s w more i) : (combined s w more).kind i=.other ↔ causes s w more i=[] := by
  cases g : causes s w more i with
  | nil => simp [combined,g]
  | cons k t =>
    have h : k ∈ causes s w more i := by rw [g];simp
    have ne := ((reasons ..).mp h).2.1
    simp [combined,g,List.headD,ne]

theorem eitherSide (s w more v a b) :
    Veto.guards v ((combined s w more).kind a) ((combined s w more).kind b)=true ↔
      (∃ k, (k=w.kind b ∨ k∈more b) ∧ matters s k) ∨
      (v=.either ∧ ∃ k, (k=w.kind a ∨ k∈more a) ∧ matters s k) := by
  have single (i) : (combined s w more).kind i≠.other ↔
       ∃ k,(k=w.kind i ∨ k∈more i) ∧ matters s k := by
    simp only [Ne,clear,← reasons]
    cases causes s w more i with
    | nil => simp
    | cons k l => exact ⟨fun _ => ⟨k,List.mem_cons_self ..⟩,fun _ h => by contradiction⟩
  rw [Veto.guards_iff,single,single]

def inspectAll (s more g m r p v w es d) := review g m r p v (combined s w more) es d

theorem noPosting (s more g m r p v w es d rows)
    (ok : inspectAll s more g m r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : Line.action l=.net i a b n) :
    causes s w more b=[] ∧ (v=.either → causes s w more a=[]) := by
  have safe := Roles.shield _ _ _ _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ mem inside net
  exact ⟨(clear ..).mp safe.1,fun h => (clear ..).mp (safe.2 h)⟩

theorem listed (w more i k) (h : k ∈ causes .shortList w more i) :
    k ∈ causes .quotation w more i := by
  obtain ⟨m,g,_,_⟩ := (reasons ..).mp h
  exact (reasons ..).mpr ⟨m,g,by decide,by simp⟩

theorem unchanged (s w more) :
    Ban.common (combined s w more)=Ban.common w := rfl

end Dogma.Offset.Register.Audit.Dates.Roles.Outlook
