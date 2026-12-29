import Dogma.InboxChoices
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)


def liftRow (a : Series.Entry) : Cell := ⟨a.history,a.row.facts,a.row.rights,.regular a.row.result⟩

@[simp] theorem old (a : Series.Entry) : previousRow (liftRow a)=a := rfl

theorem denied (s) (q : Question) (l) (x : Cell) (h : Initial .shared q.plan.notice x.facts x.prima)
    (no : x.facts.noRetention=false) : (useRights s q l x).regress=false := by
  have e : x.prima.regress=false := by
    apply Bool.eq_false_iff.mpr
    intro a
    obtain ⟨(b|b),_⟩ := h.2.mp a
    · contradiction
    · simp [no] at b
  simp [useRights,narrow,e]

theorem sharedCell (s q l x) : Valid .shared s q l x ↔
    ∃ a, x=liftRow a ∧ Series.Valid (form q l) a ∧ Respects s q l a := by
  constructor
  · rintro ⟨d,g,r,a⟩
    have m : MayClaim q.plan.notice x.facts x.prima :=
      (rights_iff ..).mp ((basic_iff ..).mpr r)
    obtain ⟨u,z⟩ := (decision_iff ..).mpr a
    rw [sharedDecision _ _ _ _ (denied s q l x r)] at u
    let out := assess x.history q.plan (useRights s q l x)
    have k : out≠.incompatible := fun e => z (u.symm.trans (congrArg Consequence.regular e))
    have orig : assess x.history q.plan x.prima=out := by
      dsimp only [out] at k ⊢
      unfold useRights at k ⊢
      rw [sameOutcome] at k ⊢
      split
      · rfl
      · next h => rw [if_neg h] at k;exact False.elim (k rfl)
    refine ⟨⟨x.history,⟨x.facts,x.prima,out⟩⟩,?_,⟨d,g,m,orig,k⟩,rfl,k⟩
    exact congrArg (Cell.mk x.history x.facts x.prima) u.symm
  · rintro ⟨a,rfl,⟨d,g,m,_,z⟩,e,_⟩
    have r : Initial .shared q.plan.notice a.row.facts a.row.rights :=
      (basic_iff ..).mp ((rights_iff ..).mpr m)
    refine ⟨d,g,r,(decision_iff ..).mp ⟨?_,fun h => z (Consequence.regular.inj h)⟩⟩
    rw [sharedDecision _ _ _ _ (denied s q l (liftRow a) r)]
    exact congrArg Consequence.regular e

theorem sharedChain (s q l xs) : Joint .shared s q l xs ↔
    ∃ as, xs=as.map liftRow ∧ Series.Consistent (form q l) as ∧
      ∀ a ∈ as, Respects s q l a := by
  constructor
  · intro j
    induction j with
    | nil => exact ⟨[],rfl,.nil,by simp⟩
    | @cons x xs v p _ ih =>
      obtain ⟨ys,rfl,k,w⟩ := ih
      obtain ⟨a,rfl,g,t⟩ := (sharedCell ..).mp v
      refine ⟨a::ys,rfl,.cons g (fun b h => p _ (List.mem_map.mpr ⟨b,h,rfl⟩)) k,?_⟩
      intro b h
      rcases List.mem_cons.mp h with rfl|h
      · exact t
      · exact w _ h
  · rintro ⟨as,rfl,c,w⟩
    induction c with
    | nil => exact .nil
    | @cons a ys v p _ ih =>
      refine .cons ((sharedCell ..).mpr ⟨a,rfl,v,w _ (List.mem_cons_self ..)⟩) ?_
        (ih (fun b h => w _ (List.mem_cons_of_mem a h)))
      intro b h
      obtain ⟨c,j,rfl⟩ := List.mem_map.mp h
      exact p _ j


end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
