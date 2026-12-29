import Dogma.RequiredDelivery
set_option autoImplicit false
namespace Dogma.SingleConform.Instruction
open Standard Standard.Conform Quality

namespace Payment
open Revision Foundations Cash




def trial (q : Integrated.Request) (s : Extra) : Item Remittance :=
  let a := q.input.story.raw.terms
  ⟨s.paymentId,a.debt,lower s.opened s.first,⟨a.original,a.creditor,a.original,a.principal⟩⟩

def retape (q : Integrated.Request) (s : Extra) (x : Item Remittance) :=
  let h := q.input.story.raw
  let es := [OutsideRole.opening q s.opened s.openingId,toLedger x]
  {q with base:={q.base with story:={q.base.story with raw:={h with events:=es}}}}

def Possible (v : Fallback) (q : Integrated.Request) (s : Extra) :=
  ∃ x, Same (retape q s x) s x ∧
    check v (order q.input.story.raw.terms s) s.first (event x s)=.yes

def canPay (v : Fallback) (q : Integrated.Request) (s : Extra) :=
  let x := trial q s
  sameTape (retape q s x) s x &&
    check v (order q.input.story.raw.terms s) s.first (event x s)==.yes

theorem earliest (v q s) (h : Possible v q s) :
    Same (retape q s (trial q s)) s (trial q s) ∧
      check v (order q.input.story.raw.terms s) s.first (event (trial q s) s)=.yes := by
  obtain ⟨x,hs,proper⟩ := h
  obtain ⟨id,_,_,_,_,ne,pos,k,op,d,_⟩ := hs
  obtain ⟨_,_,a,b,n⟩ := (check_yes ..).mp proper
  change s.first.through x.time=true at a
  change x.time.through s.due=true at b
  change x.time.day ≤ q.input.story.raw.asOf at d
  change 0 < q.input.story.raw.terms.principal at pos
  rw [id] at k
  have l := (lower_iff ..).mpr ⟨op,a⟩
  have own := (lower_iff s.opened s.first (lower s.opened s.first)).mp
    (by simp [Moment.through])
  have date : (lower s.opened s.first).day ≤ q.input.story.raw.asOf := by
    rw [Moment.through_iff] at l
    omega
  have last : (lower s.opened s.first).through s.due=true := by
    rw [Moment.through_iff] at l b ⊢
    omega
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,ne,pos,k,own.1,date,rfl⟩,
    (check_yes ..).mpr ⟨⟨rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,pos⟩,rfl,own.2,last,n⟩⟩

theorem canPay_iff (v q s) : canPay v q s=true ↔ Possible v q s := by
  simp only [canPay,Bool.and_eq_true,matches_iff,beq_iff_eq]
  exact ⟨fun e => ⟨_,e⟩,earliest v q s⟩

theorem witnessed {v q s x} (h : Same q s x)
    (full : check v (order q.input.story.raw.terms s) s.first (event x s)=.yes) :
    canPay v q s=true := by
  apply (canPay_iff ..).mpr
  obtain ⟨a,b,c,d,e,f,g,i,j,k,_⟩ := h
  exact ⟨x,⟨a,b,c,d,e,f,g,i,j,k,rfl⟩,full⟩

theorem noWindow {v q} {s : Extra} (late : s.due.through s.opened=true) :
    canPay v q s=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨x,hs,proper⟩ := (canPay_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,op,_⟩ := hs
  have b := ((check_yes ..).mp proper).2.2.2.1
  change x.time.through s.due=true at b
  rw [Moment.through_iff] at late b
  rw [Moment.before_iff] at op
  omega

def inspect (q : Integrated.Request) (p : Integrated.Policy) (v : Fallback) (s : Extra) :=
  (Cash.run q p v s).map fun u => u.map fun r => (r,canPay v q s)

theorem inspect_iff (q p v s r b) : inspect q p v s=.ok (some (r,b)) ↔
    Cash.run q p v s=.ok (some r) ∧ (b=true ↔ Possible v q s) := by
  have u : (b=true ↔ Possible v q s) ↔ canPay v q s=b := by
    rw [←canPay_iff]
    cases b <;> cases canPay v q s <;> simp
  rw [u]
  unfold inspect
  cases Cash.run q p v s with
  | error => simp [Except.map]
  | ok w => cases w <;> simp [Except.map]

end Payment
end Dogma.SingleConform.Instruction
