import Dogma.LateNeedTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Redress.Delay.Priority



structure Cause where
  interest : LossOfInterest
  portion : Part
  atTime : Moment


def sameLoss (a b : LossOfInterest) :=
  a.debt==b.debt && a.observed==b.observed && a.occurred==b.occurred && a.dueToDelay==b.dueToDelay
theorem loss_iff (a b) : sameLoss a b=true ↔ a=b := by cases a;cases b;simp [sameLoss,and_assoc]

def applies (c : Calendar) (i : InterestCase) (a : Cause) :=
  sameLoss a.interest i.lost && a.portion==i.portion && i.lost.debt==c.debt &&
  c.debt.debtor != c.debt.creditor && a.atTime.through i.lost.occurred &&
  i.lost.occurred.through i.lost.observed && covers c i.portion a.atTime && allLive c i.portion i.lost.occurred

def Ground (c : Calendar) (i : InterestCase) (a : Cause) :=
  a.interest=i.lost ∧ a.portion=i.portion ∧ i.lost.debt=c.debt ∧ c.debt.debtor≠c.debt.creditor ∧
  a.atTime.through i.lost.occurred=true ∧ i.lost.occurred.through i.lost.observed=true ∧
  i.portion.lo<i.portion.hi ∧ i.portion.hi≤c.debt.units ∧
  (∀ n, i.portion.lo≤n → n<i.portion.hi → lateDebt c n a.atTime=true) ∧
  ∀ n, i.portion.lo≤n → n<i.portion.hi → openAt c n i.lost.occurred=true

theorem applicable (c i a) : applies c i a=true ↔ Ground c i a := by
  simp [applies,Ground,loss_iff,atLoss,allLive,Part.fits,List.all_eq_true,part,and_assoc]
  intro _ _ _ _ _ _ h k
  simp [h,k]

def reason (c : Calendar) (i : InterestCase) (a : Cause) (t : Moment) :=
  if i.lost.observed.through t then
    if applies c i a then i.lost.dueToDelay else .no
  else Evidence.unknown

def option (c : Calendar) (i : InterestCase) (a : Cause) (t : Moment) :=
  reason c i a t==Evidence.yes

theorem acquired (c i a t) :
    option c i a t=true ↔ i.lost.observed.through t=true ∧ Ground c i a ∧ i.lost.dueToDelay=.yes := by
  rw [←applicable]
  cases h : i.lost.observed.through t <;> cases k : applies c i a <;> simp [option,reason,h,k]

theorem unclear (c i a t) (u : Ground c i a) (v : i.lost.observed.through t=true) :
    reason c i a t=i.lost.dueToDelay := by simp [reason,(applicable ..).mpr u,v]

def exercise (c : Calendar) (i : InterestCase) (a : Cause) (t : Moment) :=
  option c i a t && i.letter.any fun r =>
    i.lost.occurred.through r.received && reject .exclusion c i.portion a.atTime t r

def available (c : Calendar) (i : InterestCase) (a : Cause) (t : Moment) :=
  option c i a t && allLive c i.portion t && !exercise c i a t

theorem cited (c i a t) :
    exercise c i a t=true ↔ option c i a t=true ∧
       ∃ r, i.letter=some r ∧ i.lost.occurred.through r.received=true ∧
         reject .exclusion c i.portion a.atTime t r=true := by
  cases h : i.letter <;> simp [exercise,h,Option.any]

theorem still (c i a t) :
    available c i a t=true ↔ option c i a t=true ∧
      (∀ n, i.portion.lo≤n → n<i.portion.hi → openAt c n t=true) ∧ exercise c i a t=false := by
  by_cases h : option c i a t=true
  · obtain ⟨_,⟨_,_,_,_,_,_,m,n,_⟩,_⟩ := (acquired ..).mp h
    simp [available,h,allLive,Part.fits,List.all_eq_true,part,m,n]
  simp [available,h]

def same (i : InterestCase) : Cause := ⟨i.lost,i.portion,i.lost.occurred⟩

theorem coincident (c i t) : option c i (same i) t=optionAt c i t := by
  rw [Bool.eq_iff_iff,acquired,option_iff]
  constructor
  · rintro ⟨v,⟨_,_,p,q,_,u,l,h,d,_⟩,y⟩
    exact ⟨q,p,y,u,v,l,h,d⟩
  rintro ⟨q,p,y,u,v,l,h,d⟩
  refine ⟨v,⟨rfl,rfl,p,q,by simp [same,Moment.through],u,l,h,d,?_⟩,y⟩
  intro n a b
  have k := d n a b
  simp only [lateDebt,late,Bool.and_eq_true] at k
  exact k.1.1

theorem oneDate (c i t) :
    exercise c i (same i) t=used c i t ∧ available c i (same i) t=canStill c i t := by
  have eq : exercise c i (same i) t=used c i t := by
    rw [exercise,coincident,used]
    cases i.letter with
    | none => rfl
    | some r =>
      have v : (i.lost.occurred.through r.received &&
          reject .exclusion c i.portion i.lost.occurred t r) =
          reject .exclusion c i.portion i.lost.occurred t r := by
        cases a : reject .exclusion c i.portion i.lost.occurred t r
        · simp
        simp [((refusal ..).mp a).1]
      change (_ && (i.lost.occurred.through r.received &&
        reject .exclusion c i.portion i.lost.occurred t r))=_
      rw [v];rfl
  exact ⟨eq,by rw [available,coincident,eq];rfl⟩
end Dogma.Redress.Delay.Priority
