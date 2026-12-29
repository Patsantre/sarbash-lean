import Dogma.MercyMilestones


set_option autoImplicit false
namespace Dogma.Mercy.Milestones
open Notice (Sheet measure Accounting arithmetic)

def account (f : Book) (c : Moment) :=
  if valid f c then
    let r := f.proposed
    let done := whenDone f c
    let part := match done with
      | none => measure r.original.units 0 (amountAt f c c) 0
      | some t => measure r.original.units (amountAt f c t) (amountAt f c c) r.agreement.remission
    some (done,part)
  else none

theorem granted (f c t z) : account f c=some (some t,z) ↔
    Valid f c ∧ First f c t ∧
      Accounting f.proposed.original.units (amountAt f c t) (amountAt f c c)
        f.proposed.agreement.remission z := by
  by_cases h : Valid f c
  · rw [←first _ _ _ h,←arithmetic]
    cases e : whenDone f c <;> simp [account,(valid_iff ..).mpr h,h,e]
    rintro rfl
    rfl
  have k : valid f c≠true := mt (valid_iff ..).mp h
  simp [account,h,k]

theorem pending (f c z) : account f c=some (none,z) ↔
    Valid f c ∧ (¬∃ t, First f c t) ∧ Accounting f.proposed.original.units 0 (amountAt f c c) 0 z := by
  by_cases h : Valid f c
  · simp only [← first f c _ h,←arithmetic]
    cases e : whenDone f c <;> simp [account,(valid_iff ..).mpr h,h,e]
  have k : valid f c≠true := mt (valid_iff ..).mp h
  simp [account,h,k]

theorem unknown (f c) : account f c=none ↔ ¬Valid f c := by
  rw [←valid_iff]
  cases h : valid f c <;> simp [account,h]

theorem doneBefore {f c t} (v : Valid f c) (h : First f c t) : t.through c=true := by
  obtain ⟨e,m,rfl⟩ := h.2.1
  rcases List.mem_cons.mp m with rfl|p
  · exact v.2.1
  exact ((posted_iff ..).mp p).2

theorem once {f c t z} (h : account f c=some (some t,z)) :
    z.forgiven=min (f.proposed.original.units-amountAt f c t) f.proposed.agreement.remission ∧
    z.stillDue=f.proposed.original.units-(amountAt f c c+f.proposed.agreement.remission) ∧
    z.forgiven+z.received+z.stillDue=f.proposed.original.units ∧
    z.received+z.excess=amountAt f c c ∧ (z.stillDue=0 ∨ z.excess=0) := by
  obtain ⟨v,d,a⟩ := (granted ..).mp h
  have le : amountAt f c t≤amountAt f c c :=
    cut_monotone _ _ _ _ (doneBefore v d)
  unfold Accounting at a
  omega

theorem residue {f c t z} (h : account f c=some (some t,z)) :
    0<z.stillDue ↔ amountAt f c c+f.proposed.agreement.remission < f.proposed.original.units := by
  rw [(once h).2.1]
  omega

theorem previousGap {f c t z} (h : account f c=some (some t,z))
    (p : amountAt f c c+f.proposed.agreement.remission < f.proposed.original.units) :
    ∀ b cut d, Part.assess b cut≠some (some d,z) := by
  intro b cut d a
  have q := (residue h).mpr p
  have := (Part.once _ _ _ _ a).2.1
  omega

theorem unique (f c t u) (v : Valid f c) (h : First f c t) (g : First f c u) : t=u :=
  Option.some.inj (((first _ _ _ v).mpr h).symm.trans ((first _ _ _ v).mpr g))

theorem unchanged (f : Book) (c : Moment) (xs : List (Item Action)) (future : ∀ x ∈ xs, x.time.through c=false) :
    account {f with events:=f.events++xs} c=account f c := by
  have drop : posted {f with events:=f.events++xs} c=posted f c := by
    change (f.events++xs).filter _=f.events.filter _
    have tail : xs.filter (fun x => x.time.through c)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a m
      obtain ⟨k,h⟩ := List.mem_filter.mp m
      rw [future _ k] at h
      contradiction
    have main (ys : List (Item Action)) :
        (ys++xs).filter (fun x => x.time.through c)=ys.filter (fun x => x.time.through c) := by
      induction ys with
      | nil => exact tail
      | cons y ys ih => cases k : y.time.through c <;> simp [List.filter,k,ih]
    exact main _
  have same : reached {f with events:=f.events++xs} c=reached f c := by
    funext r
    simp only [reached,amountAt,drop]
  simp only [account,valid,whenDone,same,amountAt,drop]
end Dogma.Mercy.Milestones
