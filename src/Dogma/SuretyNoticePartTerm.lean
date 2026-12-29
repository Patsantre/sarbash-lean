import Dogma.SuretyNoticePartBoundary
set_option autoImplicit false

namespace Dogma.SuretyNoticePart
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open SendThenReply Life.Surety







def horizon (r : Rule) (h : History) := h.cut.day - (start r.start h.course).day

theorem term_domain (h : History) (q n) :
    Domain (h.withTerm (some n)) q ↔ Domain h q := Iff.rfl

theorem past_iff (r : Rule) (h : History) (n) :
    Past r (h.withTerm (some n)) ↔ n < horizon r h := by
  cases e : r.start <;>
    simp [Past,horizon,History.withTerm,History.course,History.cut,start,Exact.sent,Exact.served,e] <;> omega

private theorem starts (b : Clock) (h : History) (n) :
    start b (h.withTerm (some n)).course = start b h.course := by cases b <;> rfl

private theorem full_window (r : Rule) (h : History) (a : Exact.Answer) (n)
    (lo : horizon r h ≤ n) (u : (Exact.whenGiven a).through h.cut = true) :
    Window r.effect (h.withTerm (some n)) a (start r.start h.course) ↔
      (start r.start h.course).earlier (Exact.whenGiven a) = true ∧
      (r.effect = .expression ∨ ∃ t,
        h.receipts a = .reached h.file.security.ref.creditor t ∧ t.through h.cut = true) := by
  unfold horizon at lo
  have before (t : Moment) (v : t.through h.cut = true) :
      t.day ≤ (start r.start h.course).day + n := by
    rw [Moment.through_iff] at v
    omega
  constructor
  · rintro ⟨b,_,e|⟨t,i,c,_⟩⟩
    · exact ⟨b,.inl e⟩
    exact ⟨b,.inr ⟨t,i,c⟩⟩
  rintro ⟨b,e|⟨t,i,c⟩⟩
  · exact ⟨b,before _ u,.inl e⟩
  exact ⟨b,before _ u,.inr ⟨t,i,c,before _ c⟩⟩

private theorem full_approval (m r h n) (lo : horizon r h ≤ n) :
    Approval m r (h.withTerm (some n)) ↔ Prior m h ∨
      ∃ a ∈ h.papers.later, Daily.ForNew h.course a ∧ (Exact.whenGiven a).through h.cut = true ∧
        (start r.start h.course).earlier (Exact.whenGiven a) = true ∧
        (r.effect = .expression ∨ ∃ t,
          h.receipts a = .reached h.file.security.ref.creditor t ∧ t.through h.cut = true) := by
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨a,i,⟨s,t,p,e,c,b,u,d⟩,k⟩
    refine ⟨a,i,⟨s,t,p,e,c⟩,u,(full_window r h a n lo u).mp ?_⟩
    rw [← starts r.start h n]
    exact ⟨b,d,k⟩
  rintro ⟨a,i,⟨s,t,p,e,c⟩,u,w⟩
  have v := (full_window r h a n lo u).mpr w
  rw [← starts r.start h n] at v
  exact ⟨a,i,⟨s,t,p,e,c,v.1,u,v.2.1⟩,v.2.2⟩

private theorem full_gap (r h n) (lo : horizon r h ≤ n) :
    Gap r (h.withTerm (some n)) ↔ r.effect = .communication ∧
      ∃ a ∈ h.papers.later, Daily.ForNew h.course a ∧ (Exact.whenGiven a).through h.cut = true ∧
        (start r.start h.course).earlier (Exact.whenGiven a) = true ∧ h.receipts a = .unknown := by
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨a,i,⟨s,t,p,e,c,b,u,_⟩,k⟩
    rw [starts] at b
    exact ⟨a,i,⟨s,t,p,e,c⟩,u,b,k⟩
  rintro ⟨a,i,⟨s,t,p,e,c⟩,u,b,k⟩
  rw [← starts r.start h n] at b
  refine ⟨a,i,⟨s,t,p,e,c,b,u,?_⟩,k⟩
  rw [starts]
  change a.body.day ≤ (start r.start h.course).day + n
  simp only [Moment.through_iff,Exact.whenGiven] at u
  unfold horizon at lo
  omega

theorem saturated (m r h q n) (d : Domain h q) (lo : horizon r h ≤ n) :
    run m r (h.withTerm (some n)) = run m r (h.withTerm (some (horizon r h))) := by
  have k := Nat.le_refl (horizon r h)
  rw [compare_iff _ _ _ _ _ q ((term_domain h q n).mpr d)
    ((term_domain h q _).mpr d) rfl rfl]
  exact ⟨(full_approval m r h n lo).trans (full_approval m r h _ k).symm,fun _ =>
    ⟨(full_gap r h n lo).trans (full_gap r h _ k).symm,fun _ => by
      rw [past_iff,past_iff]; omega⟩⟩

private def samples {α : Type} (f : Nat → α) : Nat → List α
  | 0 => [f 0]
  | n+1 => f (n+1) :: samples f n

private theorem sampled {α : Type} (f : Nat → α) (x n) :
    x ∈ samples f n ↔ ∃ i ≤ n, f i = x := by
  induction n with
  | zero => simp [samples,eq_comm]
  | succ n ih =>
    rw [samples,List.mem_cons,ih]
    constructor
    · rintro (e|⟨i,h,k⟩)
      · exact ⟨_,Nat.le_refl _,e.symm⟩
      exact ⟨i,Nat.le_succ_of_le h,k⟩
    rintro ⟨i,h,k⟩
    by_cases a : i = n+1
    · subst i; exact .inl k.symm
    exact .inr ⟨i,by omega,k⟩




def alternatives (m : Membership) (r : Rule) (h : History) :=
  samples (fun n => (decide (n < horizon r h),run m r (h.withTerm (some n)))) (horizon r h)

theorem alternatives_iff (m r h q y elapsed) :
    (elapsed,some ⟨q,y⟩) ∈ alternatives m r h ↔
      Domain h q ∧ ∃ n, (elapsed = true ↔ Past r (h.withTerm (some n))) ∧
        Reason m r (h.withTerm (some n)) y := by
  rw [alternatives,sampled]
  constructor
  · rintro ⟨n,_,e⟩
    obtain ⟨a,b⟩ := Prod.mk.inj e
    obtain ⟨d,u⟩ := (run_iff ..).mp b
    exact ⟨(term_domain ..).mp d,n,by rw [← a,decide_eq_true_eq,past_iff],u⟩
  rintro ⟨d,n,a,u⟩
  have b := (run_iff m r _ _ _).mpr ⟨(term_domain h q n).mpr d,u⟩
  rw [past_iff] at a
  by_cases e : n ≤ horizon r h
  · refine ⟨n,e,Prod.ext ?_ b⟩
    cases elapsed <;> simp_all
  refine ⟨_,Nat.le_refl _,Prod.ext ?_ ((saturated m r h q n d (by omega)).symm.trans b)⟩
  cases elapsed <;> simp_all <;> omega




theorem silence_iff (m r h q y) (d : Domain h q)
    (prior : ¬ Prior m h) (empty : h.papers.later = []) :
    ((true,some ⟨q,y⟩) ∈ alternatives m r h ↔
      (start r.start h.course).day < h.cut.day ∧ y = .resolved .gone) ∧
    ((false,some ⟨q,y⟩) ∈ alternatives m r h ↔ y = .resolved .waiting) := by
  have silent (n) : ¬ Approval m r (h.withTerm (some n)) := by
    rintro (p|⟨a,i,_⟩)
    · exact prior p
    change a ∈ h.papers.later at i
    simp [empty] at i
  have clear (n) : ¬ Gap r (h.withTerm (some n)) := by
    rintro ⟨_,a,i,_⟩
    change a ∈ h.papers.later at i
    simp [empty] at i
  have meaning (n) : Reason m r (h.withTerm (some n)) y ↔
      if n < horizon r h then y = .resolved .gone else y = .resolved .waiting := by
    have k : (h.withTerm (some n)).term = .established := rfl
    cases y with
    | resolved s =>
      cases s <;> simp [Reason,k,silent,clear,past_iff] <;> split <;> simp_all
    | _ => simp [Reason,k,silent,clear] <;> split <;> simp
  simp only [alternatives_iff,d,meaning,past_iff,true_and]
  constructor
  · constructor
    · rintro ⟨n,a,w⟩
      have i := a.mp trivial
      rw [if_pos i] at w
      unfold horizon at i
      exact ⟨by omega,w⟩
    rintro ⟨i,rfl⟩
    have p : 0 < horizon r h := by unfold horizon; omega
    exact ⟨0,iff_of_true trivial p,by simp [p]⟩
  constructor
  · rintro ⟨n,a,w⟩
    rw [if_neg (show ¬ n < horizon r h from a.mpr)] at w
    exact w
  rintro rfl
  exact ⟨horizon r h,by simp,by simp⟩

end Dogma.SuretyNoticePart
