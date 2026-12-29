import Dogma.ElectionOrders
set_option autoImplicit false
namespace Dogma.MixedElection.History.Both
open Alternative

def source (h : History) (o : Order) (x : Event) :=
  if prior h o x then h.old else h.now

def who (h : History) (o : Order) (x : Event) := power h.v (source h o x) x.time

theorem actor {h o x} (g : Fixed h o x) :
    (who h o x).person = x.what.actor ∧ x.what.act ∈ h.old.acts ∧
    x.deal = h.old.deal ∧ x.what.debt = h.old.debt := by
  unfold who power source
  rcases g with p | ⟨_,l⟩
  · have k : prior h o x = true := (List.mem_filter.mp p.1).2
    rw [if_pos k]
    obtain ⟨d,b,_,_,w,_,i,_⟩ := p.2.1
    exact ⟨w.symm,i,d,b⟩
  · have k : later h o x = true := (List.mem_filter.mp l.1).2
    rw [if_neg (by rw [exactlyOne,k]; decide)]
    rcases l.2.1 with ⟨d,b,_,_,w,_,i,_⟩|⟨_,w,d,b,_,_,_,_,i,_⟩ <;>
      exact ⟨w.symm,i,d,b⟩

def finding (h : History) (o : Order) :=
  match pick h o with
  | none => Finding.openChoice (power h.v h.now h.t)
  | some x =>
    if h.xs.any (satisfies h.old x h.m.date) then .satisfiedBefore x (who h o x)
    else .bound x (who h o x) (h.start x) (h.balance x)

def Permitted (h : History) (o : Order) : Finding → Prop
  | .openChoice p => Free h o ∧ Authority h.v h.now h.t p
  | .satisfiedBefore x p =>
      Fixed h o x ∧ h.PaidBefore x ∧ Authority h.v (source h o x) x.time p
  | .bound x p s b =>
      Fixed h o x ∧ ¬ h.PaidBefore x ∧ Authority h.v (source h o x) x.time p ∧
        h.start x = s ∧ h.Balance x b

theorem finding_iff (h o f) (ok : Ready h) : finding h o = f ↔ Permitted h o f := by
  have w (x) : Admissible (source h o x) := by
    unfold source
    split
    · exact ok.1.1
    exact ok.1.2.1
  cases f with
  | openChoice p =>
    simp only [Permitted]
    rw [←vacant,←power_iff _ _ _ _ ok.1.2.1,finding]
    cases pick h o with
    | none => simp
    | some x => simp only; split <;> simp
  | satisfiedBefore x p =>
    simp only [Permitted]
    rw [←picked _ _ _ ok,←before_iff,←power_iff _ _ _ _ (w x),finding]
    cases pick h o with
    | none => simp
    | some y =>
      by_cases a : y = x
      · subst y; simp only; split <;> simp_all [who]
      · simp only; split <;> simp [a]
  | bound x p s b =>
    simp only [Permitted]
    rw [←picked _ _ _ ok,←before_iff,←power_iff _ _ _ _ (w x),←balance_iff,finding]
    cases pick h o with
    | none => simp
    | some y =>
      by_cases a : y = x
      · subst y; simp only; split <;> simp_all [who]
      · simp only; split <;> simp [a]



def pairs (h : History) : List (Order × Finding) :=
  if strict h then [(.speechFirst,finding h .speechFirst),(.transferFirst,finding h .transferFirst)]
  else []

theorem represented (h o f) : (o,f) ∈ pairs h ↔ Ready h ∧ Permitted h o f := by
  by_cases a : Ready h
  · have w := (strict_iff h).mpr a
    rw [←finding_iff _ _ _ a]
    cases o <;> simp [pairs,a,w,eq_comm]
  simp [pairs,strict_iff,a]

def common (h : History) : Option Transfer.Answer :=
  let a := (finding h .speechFirst).forOld
  let b := (finding h .transferFirst).forOld
  if strict h && decide (a = b) then some a else none

theorem unanimous (h y) : common h = some y ↔
    Ready h ∧ ∀ o f, (o,f) ∈ pairs h → f.forOld = y := by
  have agree (g : Ready h) (o) :
      (∀ f, (o,f) ∈ pairs h → f.forOld = y) ↔ (finding h o).forOld = y := by
    simp [represented,g,←finding_iff _ _ _ g]
  constructor
  · unfold common
    dsimp only
    split
    · next e =>
      obtain ⟨w,k⟩ := (Bool.and_eq_true ..).mp e
      have a := (strict_iff h).mp w
      have u := of_decide_eq_true k
      intro e
      have t := Option.some.inj e
      exact ⟨a,fun o => (agree a o).mpr (by cases o; exact t; exact u.symm.trans t)⟩
    · intro e; contradiction
  rintro ⟨a,l⟩
  have u := (agree a .speechFirst).mp (l _)
  have v := (agree a .transferFirst).mp (l _)
  simp only [common,(strict_iff ..).mpr a,u,v]
  simp

end Dogma.MixedElection.History.Both
