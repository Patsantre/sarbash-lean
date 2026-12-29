import Dogma.NoticeSpentTerms
set_option autoImplicit false
namespace Dogma.SuretyNoticePart.Funded.Terms
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open SendThenReply Life.Surety
open Obligations.DebtAssumption

private def through : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: through n

private theorem member (n k : Nat) : n ∈ through k ↔ n ≤ k := by
  induction k with
  | zero => simp [through]
  | succ k ih =>
    rw [through,List.mem_cons,ih]
    omega



def lengths (r : Rule) (h : History) :=
  match h.term with
  | .established => [h.course.notice.interval]
  | .unknown => through (horizon r h)

def Consistent (h : History) (n : Nat) :=
  h.term = .established → h.course.notice.interval = n

def trials (h : History) (p : Funding.Terms) (m : Membership) (r : Rule)
    (v : OldReading) (elapsed : Bool) :=
  ((lengths r h).filter (fun n => decide (n < horizon r h) == elapsed)).map
    (fun n => (n,decideCase (h.withTerm (some n)) p m r v))



def choices (h p m r v elapsed) := (trials h p m r v elapsed).map Prod.snd

def Account (h p m r v q y a) :=
  ∃ rs, Basis h (context h p m r v) q rs ∧ finish (context h p m r v) rs ⟨q,y⟩=a

theorem witness (h p m r v q y a elapsed n) :
    (n,some (⟨q,y⟩,a)) ∈ trials h p m r v elapsed ↔
    n ∈ lengths r h ∧ (elapsed = true ↔ Past r (h.withTerm (some n))) ∧
    Account h p m r v q y a ∧ Reason m r (h.withTerm (some n)) y := by
  simp only [trials,List.mem_map,List.mem_filter,Prod.mk.injEq,beq_iff_eq]
  constructor
  · rintro ⟨k,⟨i,e⟩,rfl,b⟩
    exact ⟨i,by rw [← e,decide_eq_true_eq,past_iff],(period ..).mp b⟩
  rintro ⟨i,d,c,b⟩
  refine ⟨n,⟨i,?_⟩,rfl,(period ..).mpr ⟨c,b⟩⟩
  rw [past_iff] at d
  cases elapsed <;> simp at d ⊢ <;> omega

theorem choices_iff (h p m r v q y a elapsed) :
    some (⟨q,y⟩,a) ∈ choices h p m r v elapsed ↔
    Account h p m r v q y a ∧ ∃ n, Consistent h n ∧
      (elapsed = true ↔ Past r (h.withTerm (some n))) ∧
      Reason m r (h.withTerm (some n)) y := by
  rw [choices,List.mem_map]
  constructor
  · rintro ⟨⟨n,z⟩,i,e⟩
    change z = _ at e
    subst z
    obtain ⟨d,past,c,b⟩ := (witness ..).mp i
    refine ⟨c,n,?_,past,b⟩
    intro eq
    simp [lengths,eq] at d
    exact d.symm
  rintro ⟨c,n,k,t,b⟩
  by_cases i : n ∈ lengths r h
  · exact ⟨⟨n,_⟩,(witness ..).mpr ⟨i,t,c,b⟩,rfl⟩
  have u : h.term = .unknown := by
    cases e : h.term with
    | unknown => rfl
    | established => exact False.elim (i (by simp [lengths,e,k e]))
  simp only [lengths,u,member] at i
  refine ⟨⟨horizon r h,_⟩,(witness ..).mpr ⟨by simp [lengths,u,member],?_,c,?_⟩,rfl⟩
  · rw [past_iff] at t ⊢
    exact t.trans (by omega)
  exact (same m r h y n _ (by omega) (Nat.le_refl _)).mp b

theorem exactLength (h p m r v elapsed) (known : h.term=.established) :
    choices h p m r v elapsed =
      if decide (h.course.notice.interval < horizon r h) == elapsed then
        [decideCase h p m r v] else [] := by
  have e : h.withTerm (some h.course.notice.interval) = h := by
    cases h with
    | mk f l u s => cases s <;> first | rfl | cases known
  simp only [choices,trials,lengths,known,List.filter,e]
  cases (decide (h.course.notice.interval < horizon r h) == elapsed) <;> simp [e]



theorem silence (h p m r v q y a elapsed) (u : h.term=.unknown)
    (prior : ¬ Prior m h) (empty : h.papers.later = []) :
    some (⟨q,y⟩,a) ∈ choices h p m r v elapsed ↔
    Account h p m r v q y a ∧ (elapsed = true → (start r.start h.course).day < h.cut.day) ∧
      y = .resolved (if elapsed then .gone else .waiting) := by
  have silent (n) : ¬ Approval m r (h.withTerm (some n)) := by
    rintro (p|⟨a,i,_⟩)
    · exact prior p
    change a ∈ h.papers.later at i
    simp [empty] at i
  have clear (n) : ¬ Gap r (h.withTerm (some n)) := by
    rintro ⟨_,a,i,_⟩
    change a ∈ h.papers.later at i
    simp [empty] at i
  have meaning (n) (t : elapsed = true ↔ Past r (h.withTerm (some n))) :
      Reason m r (h.withTerm (some n)) y ↔
      y = .resolved (if elapsed then .gone else .waiting) := by
    have k : (h.withTerm (some n)).term = .established := rfl
    cases y with
    | resolved s => cases s <;> cases elapsed <;> simp_all only [Reason,k,silent,clear,← t] <;> simp
    | _ => simp [Reason,k,silent,clear]
  rw [choices_iff]
  apply and_congr_right'
  constructor
  · rintro ⟨n,_,t,b⟩
    refine ⟨fun e => ?_,(meaning n t).mp b⟩
    have i := (past_iff ..).mp (t.mp e)
    unfold horizon at i
    omega
  rintro ⟨z,b⟩
  have w : ∃ n, elapsed = true ↔ Past r (h.withTerm (some n)) := by
    cases elapsed with
    | false => exact ⟨horizon r h,by simp [past_iff]⟩
    | true =>
      have j := z rfl
      exact ⟨0,by rw [past_iff]; unfold horizon; simp; omega⟩
  obtain ⟨n,t⟩ := w
  exact ⟨n,by simp [Consistent,u],t,(meaning n t).mpr b⟩

end Dogma.SuretyNoticePart.Funded.Terms
