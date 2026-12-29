import Dogma.OffsetDatesUnified
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Offset.Register.Audit.Dates

theorem qualified (g r v u x e) (ok : Fit g r e) : Fit g (Ban.registry r v u x) e := by
  intro k who c f type cp act
  cases a : r.acts c.act with
  | none => simp [Ban.registry,a] at act
  | some b =>
    simp only [Ban.registry,a,Option.map,Option.some.injEq] at act
    subst f
    exact ok _ _ _ b type cp a

theorem sameAudit (g r m p t u es d) (fit : ∀ e ∈ through es d, Fit g r e) :
    Detail.audit m r (policy p t) es d=Detail.audit m r (policy p u) es d := by
  obtain ⟨a,b⟩ := samePrefix _ _ m p t u _ {} fit
  simp only [Detail.audit,explainAll,a,b]

theorem sameVersions (g r m p t u v w es d) (fit : ∀ e ∈ through es d, Fit g r e) :
    Ban.versions m r (policy p t) v w es d=Ban.versions m r (policy p u) v w es d := by
  have same (x) := sameAudit g (Ban.registry r v w x) m p t u es d
    (fun e h => qualified _ _ _ _ _ _ (fit e h))
  simp only [Ban.versions,same]

inductive Fault where
  | order
  | statements (lst : List (Key × Defect))
  | assumptions
  deriving Repr, DecidableEq

def review (g : Grounds) (m : Copies) (r : Registry) (p : Policy)
    (v : Veto.Social) (w : Ban.Common) (es : List Event) (d : Moment) :=
  let xs := through es d
  let probs := discrepancies g r xs
  let rows := Ban.versions m r p v w es d
  if Trace.ordered xs≠true then Except.error Fault.order
  else if probs≠[] then .error (.statements probs)
  else if (Veto.worlds (Ban.common w)).isEmpty then .error .assumptions else .ok rows

theorem sameResult (g m r p t u v w es d) :
    review g m r (policy p t) v w es d=review g m r (policy p u) v w es d := by
  by_cases eq : discrepancies g r (through es d)=[]
  · simp only [review,sameVersions _ _ m p t u v w _ _ ((clear ..).mp eq)]
  · simp [review,eq]

def Valid (g : Grounds) (r : Registry) (w : Ban.Common) (es : List Event) (d : Moment) :=
  Trace.Admissible (through es d) ∧ (∀ e ∈ through es d, Fit g r e) ∧
  ∃ y, y ∈ Veto.worlds (Ban.common w)

theorem accepted (g m r p v w es d rows) :
    review g m r p v w es d=.ok rows ↔
      Valid g r w es d ∧ rows=Ban.versions m r p v w es d := by
  have h (xs : List (Bool × Bool)) : xs.isEmpty=false ↔ ∃ y, y ∈ xs := by
    cases xs with
    | nil => simp [List.isEmpty]
    | cons x xs => exact ⟨fun _ => ⟨x,List.mem_cons_self ..⟩,fun _ => rfl⟩
  simp only [review,Valid,←clear,←h,←Trace.ordered_iff]
  split
  · rename_i a;simp [a]
  split
  · rename_i b;simp [b]
  split
  · rename_i c;simp [c]
  rename_i a b c
  simp at a b c
  rw [and_iff_right (show _ ∧ _ ∧ _ from ⟨a,b,c⟩)]
  exact ⟨fun t => (Except.ok.inj t).symm,fun t => congrArg _ t.symm⟩

theorem each (g m r p v w es d rows) (ok : review g m r p v w es d=.ok rows)
    (x z ds) :
    (x,some (z,ds)) ∈ rows ↔ w.statute.allows x.1=true ∧ w.agreement.allows x.2=true ∧
      Retains m (Ban.registry r v w x) p {} (through es d) z ∧
      ds=Detail.explainRows m (Ban.registry r v w x) p {} (through es d) := by
  obtain ⟨valid,rfl⟩ := (accepted ..).mp ok
  rw [Ban.versions_iff,Detail.history]
  constructor
  · exact fun ⟨a,b,_,c,h,_⟩ => ⟨a,b,c,h⟩
  rintro ⟨a,b,c,rfl⟩
  refine ⟨a,b,valid.1,c,rfl,?_⟩
  rw [←(advance_iff ..).mpr c,Detail.scope]

theorem populated (g m r p v w es d rows) (ok : review g m r p v w es d=.ok rows) :
    (∃ x z ds, (x,some (z,ds)) ∈ rows) ∧ ∀ x, (x,none) ∉ rows := by
  have valid := ((accepted ..).mp ok).1
  constructor
  · obtain ⟨⟨l,c⟩,a⟩ := valid.2.2
    obtain ⟨u,h⟩ := (Veto.worlds_iff ..).mp a
    exact ⟨(l,c),_,_,(each _ _ _ _ _ _ _ _ _ ok _ _ _).mpr ⟨u,h,(advance_iff ..).mp rfl,rfl⟩⟩
  intro x mem
  rw [((accepted ..).mp ok).2] at mem
  have ord := (Trace.ordered_iff ..).mpr valid.1
  have eq := ((Ban.versions_iff ..).mp mem).2.2
  simp [Detail.audit,explainAll,ord] at eq
end Dogma.Offset.Register.Audit.Dates
