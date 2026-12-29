import Dogma.SeparateEvidence
set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.SeparateActs.EvidenceBook
open Offset Several
open Several.ExtraSource (Sheet sites applySheet original Prepared Settled)

def possible (v : Means.Reading) (i : Study) (z : Nat) :=
  if covered v i then some ((outcomes v i).any (fun r => r.limits.allows z)) else none

def ask (v : Means.Reading) (i : Study) : Option Evidence :=
  if covered v i then
    some (Evidence.conclude ((outcomes v i).bind fun r => ends r.limits)
      (answerAt i.acts.file.demand.what.amount))
  else none

theorem gap_iff (v i) : ask v i=none ↔ ¬Complete i := by
  simp [ask,←covered_iff v i]

def Limit (v : Means.Reading) (i : Study) (z : Nat) :=
  ∃ q n s x, let j := atSheet i q
             Branch i q n s ∧ Remaining j.file n s x ∧
               min j.file.docket.relation.bound (access v x (maximum j s))=z

theorem limits (v i z) : possible v i z=some true ↔ Complete i ∧ Limit v i z := by
  unfold possible
  split
  · rename_i h
    rw [and_iff_right ((covered_iff ..).mp h),Option.some.injEq,List.any_eq_true]
    constructor
    · rintro ⟨r,g,l⟩
      obtain ⟨q,n,s,k,rfl⟩ := (outcomes_iff ..).mp g
      obtain ⟨x,m,e⟩ := (limits_iff v k.2 _).mp l
      exact ⟨q,n,s,x,k,m,e⟩
    · rintro ⟨q,n,s,x,k,m,e⟩
      exact ⟨_,(outcomes_iff ..).mpr ⟨q,n,s,k,rfl⟩,(limits_iff v k.2 _).mpr ⟨x,m,e⟩⟩
  · rename_i h
    simp [←covered_iff v i,h]

def Reply (v : Means.Reading) (i : Study) (a : Bool) :=
  ∃ q n s x, let j := atSheet i q
             Branch i q n s ∧ Remaining j.file n s x ∧
               (a=true ↔ Allowed v j s x i.acts.file.demand.what.amount)

theorem answers {v i e} (ok : ask v i=some e) (a : Bool) :
    e.allows a=true ↔ Reply v i a := by
  unfold ask at ok
  split at ok
  · cases ok
    rw [Evidence.conclude_iff]
    constructor
    · rintro ⟨z,k,y⟩
      obtain ⟨r,m,p⟩ := Joint.collect.mp k
      obtain ⟨q,n,s,b,rfl⟩ := (outcomes_iff ..).mp m
      obtain ⟨l,h,t⟩ := (ends_iff _ _ _).mp ⟨z,p,y⟩
      obtain ⟨x,u,rfl⟩ := (limits_iff v b.2 _).mp h
      have pos : 0<i.acts.file.demand.what.amount := b.2.verified.link.2.2.2.2.2.2.1
      exact ⟨q,n,s,x,b,u,by rw [allowed_iff _ _ _ _ _ pos,←t,answerAt,decide_eq_true_eq]⟩
    · rintro ⟨q,n,s,x,b,u,y⟩
      have pos : 0<i.acts.file.demand.what.amount := b.2.verified.link.2.2.2.2.2.2.1
      rw [allowed_iff _ _ _ _ _ pos] at y
      have h := (limits_iff v b.2 _).mpr ⟨x,u,rfl⟩
      obtain ⟨z,k,t⟩ := (ends_iff _ i.acts.file.demand.what.amount a).mpr
        ⟨_,h,by cases a <;> simp [answerAt] at y ⊢ <;> exact y⟩
      exact ⟨z,Joint.collect.mpr ⟨_,(outcomes_iff ..).mpr ⟨q,n,s,b,rfl⟩,k⟩,t⟩
  · cases ok

theorem interpret (v i e) :
    ask v i=some e ↔ Complete i ∧ ∀ a, e.allows a=true ↔ Reply v i a := by
  constructor
  · intro h
    refine ⟨?_,answers h⟩
    apply Classical.byContradiction
    intro n
    rw [(gap_iff ..).mpr n] at h
    contradiction
  · rintro ⟨p,g⟩
    cases k : ask v i with
    | none => exact False.elim ((gap_iff ..).mp k p)
    | some z =>
      have j (a) := (answers k a).trans (g a).symm
      have t := j true
      have f := j false
      cases z <;> cases e <;> first | rfl | (revert t f; decide)

theorem oneBranch (i q n s) (b : Branch i q n s) (v) : ∃ a, Reply v i a := by
  let j := atSheet i q
  have k := bounds b.2
  have u : Remaining j.file n s (n-used j.file s) := (live _ _ _ 0 k.1 k.2).1
  by_cases h : Allowed v j s (n-used j.file s) i.acts.file.demand.what.amount
  · exact ⟨true,q,n,s,_,b,u,iff_of_true rfl h⟩
  · exact ⟨false,q,n,s,_,b,u,iff_of_false Bool.false_ne_true h⟩

theorem conflict (v i) :
    ask v i=some .conflict ↔ Prepared i.acts.file ∧ ¬∃ q, Fits i q := by
  rw [interpret]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h.1,?_⟩
    rintro ⟨q,k⟩
    obtain ⟨n,s,b⟩ := h.2 q k
    obtain ⟨a,j⟩ := oneBranch i q n s ⟨k,b⟩ v
    have w := (g a).mpr j
    cases a <;> contradiction
  · rintro ⟨p,n⟩
    refine ⟨⟨p,fun q j => False.elim (n ⟨q,j⟩)⟩,?_⟩
    intro a
    constructor
    · intro g
      cases a <;> contradiction
    · rintro ⟨q,_,_,_,b,_⟩
      exact False.elim (n ⟨q,b.1⟩)

end Dogma.Secondary.Means.Instant.SeparateActs.EvidenceBook
