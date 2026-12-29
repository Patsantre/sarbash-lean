import Dogma.ElectionAgreement
set_option autoImplicit false
namespace Dogma.MixedElection.History.Both
open Alternative

theorem oldReady {h} (g : Simultaneous.Ready h) : Ready h := by
  refine ⟨g.1,?_,g.2.2⟩
  intro x m r e
  simp only [relevant,Bool.and_eq_true,beq_iff_eq] at r
  exact (g.2.1 x m r.1 r.2 e).1

theorem silent {h} (g : Simultaneous.Ready h) (x) (m : x ∈ h.xs)
    (e : x.time = h.m.date) :
    can h.v h.old h.m.date x = false ∧ h.candidate x = false := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro c
    have k := (can_iff ..).mp c
    exact (g.2.1 x m k.1 k.2.1 e).2.1 k
  apply Bool.eq_false_iff.mpr
  intro c
  rcases (h.candidate_iff ..).mp c with k|⟨k,_⟩
  · exact (g.2.1 x m k.1 k.2.1 e).2.2 k
  have q := k.1.2.2.1
  simp only [e,Moment.before_iff] at q
  omega

private theorem skip (xs : List Event) (p a b : Event → Bool)
    (eq : ∀ x ∈ xs, a x ≠ b x → p x = false) :
    (xs.filter a).find? p = (xs.filter b).find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have k := ih (fun y m => eq y (List.mem_cons_of_mem _ m))
    have c := eq x (by simp)
    cases e : a x <;> cases d : b x <;>
      simp [e,d,List.filter,List.find?,k] at c ⊢ <;> simp [c]

theorem samePick (h o) (g : Simultaneous.Ready h) : pick h o = h.pick := by
  have a : first h o = h.left.find? (can h.v h.old h.m.date) := by
    apply skip
    intro x m q
    by_cases eq : x.time = h.m.date
    · exact (silent g x m eq).1
    simp [prior,eq] at q
  have b : second h o = h.right.find? h.candidate := by
    apply skip
    intro x m q
    by_cases eq : x.time = h.m.date
    · exact (silent g x m eq).2
    simp [later,eq] at q
  rw [pick,a,b,History.pick]
  cases h.left.find? (can h.v h.old h.m.date) <;> rfl

theorem previous {h z} (v : Simultaneous.review h = some z) (o) :
    (o,z) ∈ pairs h := by
  obtain ⟨g,rfl⟩ := (Simultaneous.review_iff ..).mp v
  have r := oldReady g
  rw [represented,←finding_iff _ _ _ r]
  refine ⟨r,?_⟩
  rw [finding,samePick h o g,History.finding]
  cases m : h.pick with
  | none => rfl
  | some x =>
    have a := (h.picked_iff _ (Simultaneous.ordered _ g)).mp m
    have neq : x.time ≠ h.m.date := by
      rcases a with b|⟨_,b⟩
      · have p : x.time.earlier h.m.date = true := (List.mem_filter.mp b.1).2
        intro w
        simp [w,Moment.before_iff] at p
      · have p : h.m.date.earlier x.time = true := (List.mem_filter.mp b.1).2
        intro w
        simp [w,Moment.before_iff] at p
    have agreement : who h o x = h.actor x := by
      simp [who,source,prior,neq,History.actor,History.side]
    simp only [agreement]

theorem previousAnswer {h z} (v : Simultaneous.review h = some z) :
    common h = some z.forOld := by
  apply (unanimous ..).mpr
  have r := oldReady ((Simultaneous.review_iff ..).mp v).1
  refine ⟨r,?_⟩
  intro o f a
  have m := (finding_iff _ _ _ r).mpr ((represented ..).mp (previous v o)).2
  have n := (finding_iff _ _ _ r).mpr ((represented ..).mp a).2
  rw [n.symm.trans m]

end Dogma.MixedElection.History.Both
