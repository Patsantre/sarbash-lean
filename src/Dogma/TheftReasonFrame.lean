import Dogma.TheftOnce



set_option autoImplicit false

namespace Dogma.Impediment.Delay.Theft.Reason
open Redress.Delay

def recordOK (x : Case) :=
  let m := x.price
  m.breach == x.failure.breach && m.portion == Part.mk 0 1 &&
    x.theft.when.through m.damage.atTime && m.damage.atTime.through m.shown &&
    m.shown.through x.atCut && addressed x

def frame (x : Case) :=
  let c := x.calendar
  let i := x.failure.breach
  x.sale.b == c.debt && c.debt == i.debt && i.kind == Redress.Breach.missing &&
    i.event == c.due && x.sale.formed.through c.due &&
    c.debt.debtor != c.debt.creditor && c.debt.units == 1 && !blocked x.sale.initial &&
    later x.sale x.theft x.atCut && openAt c 0 x.theft.when &&
    matched x.theft x.atCut x.holder && !interrupted c x.theft && recordOK x


def initialAnswer (x : Case) : Evidence :=
  if start x then statusAt x.failure x.atCut else .no

theorem admission (x : Case) :
    complete x = true ↔ frame x = true ∧ known (initialAnswer x) = true := by
  rw [intake]
  have g : known (initialAnswer x) = true ↔
      start x = false ∨ known (statusAt x.failure x.atCut) = true := by
    cases h : start x <;> simp [initialAnswer,h,known]
  rw [g]
  conv =>
    rhs
    lhs
    simp only [frame,recordOK,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne,
      afterwards,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s⟩ =>
      ⟨⟨a,b,c,d,e,f,g,h,i,j,k,l,n,o,p,q,r,s⟩,m⟩,
    fun ⟨⟨a,b,c,d,e,f,g,h,i,j,k,l,n,o,p,q,r,s⟩,m⟩ =>
      ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s⟩⟩

theorem heard (r u x) :
    (hear r u x).isSome = true ↔ frame x = true ∧ known (initialAnswer x) = true := by
  rw [← admission]
  cases h : complete x <;> simp [hear,h]

theorem pending (r u x) (a : start x = true)
    (p : statusAt x.failure x.atCut = .unknown) : hear r u x = none := by
  have n : complete x = false := by
    rw [← Bool.not_eq_true,admission]
    simp [initialAnswer,a,p,known]
  simp [hear,n]

def bill (x : Case) := Redress.newDuty x.failure.breach x.price.damage
def awardIf (x : Case) (k : Bool) := if k then some (bill x) else none

theorem amountPositive (x) (h : frame x = true) : 0 < x.price.damage.units := by
  simp only [frame,recordOK,addressed,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2.2.2

theorem diligent (x) (h : frame x = true) : localFault x.holder x.atCut = .diligent := by
  simp only [frame,Bool.and_eq_true] at h
  exact storage _ _ _ h.1.1.2

theorem timeOrder (x) (h : frame x = true) :
    x.theft.when.through x.price.damage.atTime = true ∧
    x.price.damage.atTime.through x.price.shown = true ∧
    x.price.shown.through x.atCut = true ∧
    x.price.damage.atTime.through x.atCut = true := by
  simp only [frame,recordOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_,e⟩,s⟩,t⟩,_⟩ := h.2
  refine ⟨e,s,t,?_⟩
  simp only [Moment.through_iff] at s t ⊢
  omega

theorem accident (x u) (h : frame x = true) :
    accidentClaim x u = awardIf x (exposed x u && x.theftCaused) := by
  obtain ⟨a,_,_,b⟩ := timeOrder _ h
  simp only [frame,recordOK,addressed,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    afterwards,decide_eq_true_eq,and_assoc] at h
  obtain ⟨s,c,_,_,_,_,_,_,e,_,_,_,_,_,_,_,_,d,o,i,v,r,n⟩ := h
  simp [accidentClaim,Redress.consequence,Redress.relevant,Redress.Delay.incident,
    casualty,awardIf,bill,Redress.newDuty,e.1,s,← c,a,b,d,o,i,v,r,n,Bool.and_comm]

theorem delay (x) (h : frame x = true) :
    lateClaim x = awardIf x (initialAnswer x == .yes && x.price.damage.linked) := by
  cases k : start x with
  | false => simp [lateClaim,initialAnswer,k,awardIf]
  | true =>
    obtain ⟨a,b,t,z⟩ := timeOrder _ h
    simp only [frame,recordOK,addressed,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
      afterwards,decide_eq_true_eq,and_assoc] at h
    obtain ⟨_,c,g,m,_,_,_,_,_,_,_,_,p,q,_,_,_,d,o,i,v,r,n⟩ := h
    have time : x.calendar.due.earlier x.price.damage.atTime = true ∧
        x.calendar.due.earlier x.atCut = true := by
      have startTime := ((Edge.first_iff ..).mp k).1
      simp only [Moment.before_iff,Moment.through_iff] at startTime a z ⊢
      constructor <;> omega
    have first : Edge.first x.calendar ⟨0,1⟩ x.atCut = true :=
      (Edge.first_iff ..).mpr ⟨time.2,((Edge.first_iff ..).mp k).2⟩
    have ready : Edge.ready x.calendar ⟨0,1⟩ x.failure x.atCut x.price = true := by
      simp [Edge.ready,p,q,← c,g,m,time.1,b,t,first]
    have le : x.calendar.due.through x.price.damage.atTime = true := by
      have earlier := time.1
      simp only [Moment.before_iff,Moment.through_iff] at earlier ⊢
      omega
    cases st : statusAt x.failure x.atCut <;> unfold statusAt at st <;>
      simp [lateClaim,k,Edge.calculate,ready,Redress.Fault.award,statusAt,st,
        Redress.consequence,Redress.relevant,initialAnswer,awardIf,bill,g,m,← c,
        d,o,v,r,i,n,le,z]

end Dogma.Impediment.Delay.Theft.Reason
