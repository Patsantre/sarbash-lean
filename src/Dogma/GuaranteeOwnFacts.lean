import Dogma.GuaranteePleas


set_option autoImplicit false
namespace Dogma.Guarantee.Autonomy.Pleas.Scope
open Certificate (Paper)

def pad (k : Key) : Plea := ⟨k,.own,0,.unknown,false⟩
def file (d : Paper) (ps : List Plea) :=
  d.text.requiredFacts.map pad ++ ps.filter (mayUse .text d)
def admissible (d : Paper) (ps : List Plea) (a : Key → Bool) :=
  ∀ k ∈ d.text.requiredFacts, observed ps k (a k)=true

private theorem sides (p : Plea) (xs ys : List Plea) :
    p ∈ xs ++ ys ↔ p ∈ xs ∨ p ∈ ys := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,or_assoc]

theorem facts_iff (d ps a) : Consistent (file d ps) a ↔ admissible d ps a := by
  constructor
  · intro h k m
    rw [observed_iff]
    rintro p r rfl
    exact h p (List.mem_append_of_mem_right _ (List.mem_filter.mpr ⟨r,(written ..).1.mpr m⟩))
  · intro h p r
    simp only [file,sides] at r
    rcases r with x|x
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp x
      rfl
    · obtain ⟨r,u⟩ := List.mem_filter.mp x
      exact (observed_iff ..).mp (h _ ((written ..).1.mp u)) p r rfl

theorem grounds (d ps a) :
    bars .text d (file d ps) a = d.text.requiredFacts.any a := by
  apply Bool.eq_iff_iff.mpr
  rw [bar_iff,List.any_eq_true]
  constructor
  · rintro ⟨p,_,u,k⟩; exact ⟨p.key,(written ..).1.mp u,k⟩
  · rintro ⟨k,m,r⟩
    exact ⟨pad k,List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨k,m,rfl⟩),
      (written ..).1.mpr m,r⟩

def answer (d : Paper) (ps : List Plea) (due : Nat) := resolutions .text d (file d ps) due

theorem answer_iff (d ps due b n) :
    (b,n) ∈ answer d ps due ↔
    (∃ a, admissible d ps a ∧ d.text.requiredFacts.any a=b) ∧
      n=(if b then 0 else due) := by
  simp only [answer,results,facts_iff,grounds]

theorem independent (d e : Paper) (ps qs due b n)
    (same : d.text.requiredFacts=e.text.requiredFacts)
    (facts : ∀ k ∈ d.text.requiredFacts, ∀ z, observed ps k z=observed qs k z) :
    (b,n) ∈ answer d ps due ↔ (b,n) ∈ answer e qs due := by
  rw [answer_iff,answer_iff]
  have u (a) : admissible d ps a ↔ admissible e qs a := by
    unfold admissible
    rw [←same]
    exact forall_congr' fun k => forall_congr' fun r => by rw [facts k r]
  simp only [u,same]

theorem external (d ps due b n) (p : Plea) (h : p.key ∉ d.text.requiredFacts) :
    (b,n) ∈ answer d (p::ps) due ↔ (b,n) ∈ answer d ps due := by
  apply independent _ _ _ _ _ _ _ rfl
  intro k m z
  have g : p.key ≠ k := fun r => h (r.symm ▸ m)
  simp [observed,g]

def inspect (d : Paper) (ps : List Plea) (issuer : Person)
    (marks : List Certificate.Attestation) (e : Evidence)
    (history : Obligations.IndependentGuarantee.Case Key Person) (t : Moment) :=
  match Certificate.inspect d issuer marks e history t with
  | some (.nominal n) => some (closed ps,answer d ps n)
  | _ => none

theorem inspect_iff (d ps issuer marks e history t whole b n) :
    (∃ xs, inspect d ps issuer marks e history t=some (whole,xs) ∧ (b,n) ∈ xs) ↔
    ∃ due, Certificate.inspect d issuer marks e history t=some (.nominal due) ∧
      closed ps=whole ∧ (∃ a, admissible d ps a ∧ d.text.requiredFacts.any a=b) ∧
      n=(if b then 0 else due) := by
  unfold inspect
  cases Certificate.inspect d issuer marks e history t with
  | none => simp
  | some k => cases k <;> simp [answer_iff,and_assoc]

end Dogma.Guarantee.Autonomy.Pleas.Scope
