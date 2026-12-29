import Dogma.OffsetRoleAct
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.Register.Audit.Dates.Roles

def papers (g : Grounds) (r : Index) : Registry := {register g r with acts:=r.acts}




def review (g : Grounds) (m : Copies) (r : Index) (p : Policy)
    (v : Veto.Social) (w : Ban.Common) (es : List Event) (d : Moment) :=
  let xs := through es d
  let probs := discrepancies g (papers g r) xs
  let rows := Ban.versions m (register g r) (runPolicy p) v w es d
  if Trace.ordered xs≠true then Except.error Fault.order
  else if probs≠[] then .error (.statements probs)
  else if (Veto.worlds (Ban.common w)).isEmpty then .error .assumptions else .ok rows

theorem sameResult (g m r p t u v w es d) :
    review g m r (policy p t) v w es d=review g m r (policy p u) v w es d := rfl

def Valid (g : Grounds) (r : Index) (w : Ban.Common) (es : List Event) (d : Moment) :=
  Trace.Admissible (through es d) ∧ (∀ e ∈ through es d, Fit g (papers g r) e) ∧
  ∃ y, y ∈ Veto.worlds (Ban.common w)

theorem accepted (g m r p v w es d rows) :
    review g m r p v w es d=.ok rows ↔
      Valid g r w es d ∧ rows=Ban.versions m (register g r) (runPolicy p) v w es d := by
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
      Retains m (Ban.registry (register g r) v w x) (runPolicy p) {} (through es d) z ∧
      ds=Detail.explainRows m (Ban.registry (register g r) v w x) (runPolicy p) {} (through es d) := by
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

theorem permits (g m r p v w es d x z ds) :
    (∃ rows, review g m r p v w es d=.ok rows ∧ (x,some (z,ds)) ∈ rows) ↔
      Valid g r w es d ∧ w.statute.allows x.1=true ∧ w.agreement.allows x.2=true ∧
      Retains m (Ban.registry (register g r) v w x) (runPolicy p) {} (through es d) z ∧
      ds=Detail.explainRows m (Ban.registry (register g r) v w x) (runPolicy p) {} (through es d) := by
  constructor
  · rintro ⟨_,ok,h⟩
    exact ⟨((accepted ..).mp ok).1,(each _ _ _ _ _ _ _ _ _ ok _ _ _).mp h⟩
  rintro ⟨valid,h⟩
  have ok := (accepted g m r p v w es d _).mpr ⟨valid,rfl⟩
  exact ⟨_,ok,(each _ _ _ _ _ _ _ _ _ ok _ _ _).mpr h⟩

theorem original (g : Grounds) (r : Registry) (p m v w es d)
    (claims : ∀ k a, r.rights k=some a → a.permittedEarly=g.special a.b a.term)
    (acts : ∀ k f, r.acts k=some f → f.d.passive.permittedEarly=g.special f.d.passive.b f.d.passive.term) :
    review g m (index r) p v w es d=Dates.review g m r p v w es d := by
  have eq : register g (index r)=r := by
    have a : (register g (index r)).rights=r.rights := by
      funext k
      cases h : r.rights k with
      | none => simp [register,index,h]
      | some u => simp [register,index,h,title,Title.asActive,←claims k u h]
    have b : (register g (index r)).acts=r.acts := by
      funext k
      cases h : r.acts k with
      | none => simp [register,index,h]
      | some u => simp [register,index,h,encode,title,Title.asActive,←acts k u h]
    change Registry.mk (register g (index r)).rights r.born (register g (index r)).acts r.copies=r
    rw [a,b]
  have same : discrepancies g (papers g (index r)) (through es d)=discrepancies g r (through es d) := rfl
  have keep : Dates.review g m r (runPolicy p) v w es d=Dates.review g m r p v w es d :=
    Dates.sameResult g m r p .active p.law.mature v w es d
  rw [←keep]
  simp only [review,Dates.review,same,eq]

end Dogma.Offset.Register.Audit.Dates.Roles
