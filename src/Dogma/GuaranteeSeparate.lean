import Dogma.GuaranteeBundle
set_option autoImplicit false
namespace Dogma.Guarantee.Call.Bundle

theorem found (r : Need) (xs : List Annexure) (a)
    (m : a ∈ xs) (ok : appears a r=true) : ∃ ys, Pick r xs ys := by
  induction xs with
  | nil => cases m
  | cons b xs ih =>
    rcases List.mem_cons.mp m with eq|k
    · subst b; exact ⟨xs,.front ok⟩
    obtain ⟨ys,v⟩ := ih k
    exact ⟨b::ys,.skip v⟩

theorem keep {r xs ys} (p : Pick r xs ys) (a) (m : a ∈ xs) (other : a.kind≠r.kind) :
    a ∈ ys := by
  induction p with
  | front h =>
    rcases List.mem_cons.mp m with eq|k
    · subst a; simp [appears] at h;exact False.elim (other h.1.1)
    exact k
  | skip _ ih =>
    rcases List.mem_cons.mp m with eq|k
    · exact List.mem_cons.mpr (.inl eq)
    exact List.mem_cons.mpr (.inr (ih k))

theorem distinct (rs : List Need) (xs : List Annexure)
    (unique : EventKeys.Unique (rs.map (·.kind)))
    (ok : ∀ r ∈ rs, ∃ a ∈ xs, appears a r=true) : Fits rs xs := by
  induction rs generalizing xs with
  | nil => exact .nil
  | cons r rs ih =>
    cases unique with
    | add unused rest =>
      obtain ⟨a,m,h⟩ := ok r (.head _)
      obtain ⟨ys,w⟩ := found r xs a m h
      refine .cons w (ih ys rest ?_)
      intro q member
      obtain ⟨b,n,v⟩ := ok q (.tail _ member)
      refine ⟨b,keep w b n ?_,v⟩
      have e : b.kind=q.kind := by simp [appears] at v;exact v.1.1
      exact fun k => unused (List.mem_map.mpr ⟨q,member,e.symm.trans k⟩)

theorem singleKind (g p f) (h : paperwork g p f=true)
    (u : EventKeys.Unique (p.required.map (·.kind))) :
    Fits p.required f.main.annexes := by
  apply distinct _ _ u
  intro r m
  exact List.any_eq_true.mp (List.all_eq_true.mp ((Bool.and_eq_true ..).mp h).2 r m)

end Dogma.Guarantee.Call.Bundle
