import Dogma.LatePrior
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Redress.Delay.Priority
theorem blocked (c i a t n) (l : i.portion.lo≤n) (r : n<i.portion.hi)
    (p : prevents c n a.atTime=true ∨ openAt c n i.lost.occurred=false) :
    option c i a t=false ∧ exercise c i a t=false ∧ available c i a t=false := by
  have no : option c i a t=false := by
    rw [←Bool.not_eq_true,acquired]
    rintro ⟨_,⟨_,_,_,_,_,_,_,_,late,live⟩,_⟩
    rcases p with q|q
    · exact Bool.noConfusion ((late _ l r).symm.trans (excludes _ _ _ q).1)
    exact Bool.noConfusion ((live _ l r).symm.trans q)
  exact ⟨no,by simp [exercise,no],by simp [available,no]⟩

def afterNotice (c : Calendar) (i : InterestCase) (a : Cause) (t : Moment) :=
  if exercise c i a t then
    match i.letter with
    | none => c
    | some r => recordEnd .exclusion c i.portion a.atTime t r
  else c

theorem effect (c i a t r n d) (p : i.letter=some r) :
    openAt (afterNotice c i a t) n d=true ↔
      openAt c n d=true ∧
        (exercise c i a t=true → i.portion.covers n=true → d.earlier r.received=true) := by
  cases e : exercise c i a t
  · simp [afterNotice,e]
  · obtain ⟨_,s,eq,_,h⟩ := (cited ..).mp e
    rw [p] at eq
    cases eq
    simp [afterNotice,e,p,remaining,h]

theorem effectiveDate (c i a t r) (p : i.letter=some r) (yes : exercise c i a t=true) :
    a.atTime.through i.lost.occurred=true ∧ i.lost.occurred.through r.received=true ∧
      r.deal=c.debt.deal ∧ r.forKey=c.debt.key ∧ r.byWhom=c.debt.creditor ∧
      r.toWhom=c.debt.debtor ∧ r.received.through t=true ∧
      ∀ n, i.portion.lo≤n → n<i.portion.hi → openAt c n r.received=true := by
  obtain ⟨o,u,q,k,j⟩ := (cited ..).mp yes
  rw [p] at q;cases q
  have when := ((acquired ..).mp o).2.1.2.2.2.2.1
  obtain ⟨_,_,_,live,d,f,who,other,_,atCut,_⟩ := (refusal ..).mp j
  exact ⟨when,k,d,f,who,other,atCut,live⟩

theorem unchanged (c i t) : afterNotice c i (same i) t=afterLetter c i t := by
  simp only [afterNotice,(oneDate ..).1,afterLetter];rfl

def pay (v : Scope) (c : Calendar) (i : InterestCase) (a : Cause) (b : Fault.File) (t : Moment) (l : Loss) :=
  if option c i a t && (v==.autonomous || exercise c i a t) && b.breach.event==a.atTime
  then delayLoss c i.portion b t l else none

theorem owing (v c i a b t l d) :
    pay v c i a b t l=some d ↔
      option c i a t=true ∧ (v=.autonomous ∨ exercise c i a t=true) ∧
      b.breach.event=a.atTime ∧ c.debt=b.breach.debt ∧ b.breach.kind=.missing ∧
      Fault.award .business .text b t l=some d := by
  simp only [pay,Defects.if_result,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,delay_iff,and_assoc]
  constructor
  · rintro ⟨o,q,h,debt,_,z⟩;exact ⟨o,q,h,debt,z⟩
  rintro ⟨o,q,h,debt,z⟩
  obtain ⟨_,⟨_,_,_,_,_,_,p,u,k,_⟩,_⟩ := (acquired ..).mp o
  exact ⟨o,q,h,debt,by rw [h]; exact (atLoss ..).mpr ⟨p,u,k⟩,z⟩
end Dogma.Redress.Delay.Priority
