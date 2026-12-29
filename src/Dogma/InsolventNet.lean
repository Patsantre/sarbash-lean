import Dogma.InsolventCutTests



set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction.Insolvent

structure Line where
  gone : Loss
  whole : Ratio
  parts : Account
  deriving Repr, DecidableEq

def openPart (l : Line) := Ratio.mk l.parts.openAmount l.whole.count
def beyond (l : Line) := Ratio.mk l.parts.extra l.whole.count

def before (d : Case) (p : Person) :=
  receivedBack d.origin d.endRecord.when p

def net (d : Case) (c s : Moment) (p : Person) := do
  let r ← finish d c s
  let z ← Risk.claim d.origin (failure d r) p
  if before d p>r.original then none else
    return Line.mk r z (settle z.total (receivedBack d.origin c p*z.count))

theorem settled (d c s p l) : net d c s p=some l ↔
    finish d c s=some l.gone ∧ Risk.claim d.origin (failure d l.gone) p=some l.whole ∧
    before d p≤l.gone.original ∧
    Balances l.whole.total (receivedBack d.origin c p*l.whole.count) l.parts := by
  cases l with
  | mk r q a =>
    simp only [net,bind,Option.bind_eq_some,←settle_iff]
    constructor
    · rintro ⟨k,h,z,g,w⟩
      split at w
      · contradiction
      next v =>
        cases w
        exact ⟨h,g,Nat.le_of_not_gt v,rfl⟩
    rintro ⟨h,g,l,rfl⟩
    exact ⟨_,h,_,g,by rw [if_neg (Nat.not_lt.mpr l)];rfl⟩

theorem once {d c s p l} (h : net d c s p=some l) :
    p≠d.origin.payer ∧ p≠d.openFor ∧ p∈ids d.origin ∧
    0<l.whole.count ∧ l.whole.count+1=(ids d.origin).length ∧
    l.whole.total=l.gone.original*l.whole.count+l.gone.extinguished ∧
    l.parts.credited+(openPart l).total=l.whole.total ∧
    l.parts.credited+(beyond l).total=receivedBack d.origin c p*l.whole.count ∧
    ((openPart l).total=0 ∨ (beyond l).total=0) := by
  obtain ⟨g,b,_,w⟩ := (settled ..).mp h
  obtain ⟨m,a,i,n,q⟩ := (Risk.exclusion ..).mp b
  obtain ⟨t,u,_⟩ := Risk.survivors a
  have k : l.gone.original*(ids d.origin).length=d.origin.b.file.face :=
    ((integer_iff ..).mp (canDivide g).2.1).2
  have e := (loss g).2.2.2.1
  refine ⟨m,n,i,by rw [q];exact u,by rw [q];exact t,?_,w⟩
  rw [q]
  simp only [Risk.finalShare,failure] at *
  rw [←k,←t,Nat.mul_succ,Nat.add_sub_assoc (show l.gone.returned≤l.gone.original by
    rw [←e];exact Nat.le_add_right ..)]
  rw [show l.gone.original-l.gone.returned=l.gone.extinguished by
    rw [←e,Nat.add_sub_cancel_left]]

theorem noFull {d c s p l} (h : net d c s p=some l)
    (paid : 0<receivedBack d.origin c p) (pos : 0<l.whole.total) :
    (openPart l).total<l.whole.total := by
  have e := (once h).2.2.2.1
  have q := Nat.mul_pos paid e
  have a := (settled ..).mp h
  change l.parts.openAmount<l.whole.total
  obtain ⟨x,y,z⟩ := a.2.2.2
  rcases z with z|z
  · rw [z];exact pos
  · rw [z,Nat.add_zero] at y
    have k : 0<l.parts.credited := by rw [y];exact q
    rw [←x];exact Nat.lt_add_of_pos_left k
end Dogma.Plural.ShareBack.Fraction.Insolvent
