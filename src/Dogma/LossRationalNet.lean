import Dogma.LossRational


set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Plural.ShareBack.Fraction.Insolvent.Rational

structure Outcome where
  gone : Ratio
  whole : Ratio
  parts : Account
  deriving Repr, DecidableEq

def remains (l : Outcome) := Ratio.mk l.parts.openAmount l.whole.count
def repay (d : Case) (c : Moment) (p : Person) (z : Ratio) :=
  Outcome.mk (lost d c) z (settle z.total (receivedBack d.origin c p*z.count))

def check (d : Case) (c s : Moment) (p : Person) :=
  if valid d c s && decide (before d p*count d ≤ amount d)
  then (Risk.claim (base d).origin (failed d c) p).map (repay d c p)
  else none

def Eligible (d : Case) (c s : Moment) (p : Person) :=
  Closed d c s ∧ before d p*count d ≤ amount d ∧
  p≠d.origin.payer ∧ p∈ids d.origin ∧ p≠d.openFor

theorem due (d c s p l) : check d c s p=some l ↔ Eligible d c s p ∧
    l=repay d c p (Risk.finalShare (base d).origin (failed d c)) := by
  unfold check
  split
  · rename_i h
    simp only [Bool.and_eq_true,exact,decide_eq_true_eq] at h
    constructor
    · intro k
      obtain ⟨q,w,y⟩ := Option.map_eq_some.mp k
      obtain ⟨e,_,m,b,rfl⟩ := (Risk.exclusion ..).mp w
      exact ⟨⟨h.1,h.2,e,m,b⟩,y.symm⟩
    rintro ⟨⟨g,_,e,m,b⟩,rfl⟩
    exact Option.map_eq_some.mpr ⟨_,(Risk.exclusion ..).mpr ⟨e,(clear _ _ _ g).2.2.1,m,b,rfl⟩,rfl⟩
  · rename_i h
    simp only [Bool.and_eq_true,exact,decide_eq_true_eq] at h
    exact ⟨by intro a;contradiction,fun k => (h ⟨k.1.1,k.1.2.1⟩).elim⟩

theorem receipt {d c s p l} (h : check d c s p=some l) :
    Eligible d c s p ∧ 0<l.whole.count ∧ l.whole.count+1=count d ∧
    l.whole.total+remitted d c=amount d ∧
    l.gone.total+remitted d c*l.gone.count=amount d ∧
    l.parts.credited+(remains l).total=l.whole.total ∧
    l.parts.credited+l.parts.extra=receivedBack d.origin c p*l.whole.count ∧
    ((remains l).total=0 ∨ l.parts.extra=0) := by
  obtain ⟨g,rfl⟩ := (due ..).mp h
  obtain ⟨_,_,k,i,m,_⟩ := shared _ _ _ g.1
  have n := (clear _ _ _ g.1).2.2.2.1
  exact ⟨g,m,i,k,(Nat.add_comm _ _).trans n,(settle_iff ..).mp rfl⟩

theorem noSelf (d c s) : check d c s d.origin.payer=none ∧ check d c s d.openFor=none := by
  constructor
  · cases a : check d c s d.origin.payer with
    | none => rfl
    | some l => exact (((due ..).mp a).1.2.2.1 rfl).elim
  · cases a : check d c s d.openFor with
    | none => rfl
    | some l => exact (((due ..).mp a).1.2.2.2.2 rfl).elim

theorem same {d c s p l} (h : net d c s p=some l) :
    check d c s p=some ⟨lost d c,l.whole,l.parts⟩ ∧
    (lost d c).total=l.gone.extinguished*(lost d c).count := by
  obtain ⟨u,m,k,b⟩ := (settled ..).mp h
  obtain ⟨v,j⟩ := prior _ _ _ _ u
  have w := (facts ..).mp ((finish_iff ..).mp u).1
  have orig := w.1
  have same : base d=d := by simp [base,orig.symm]
  have a := (canDivide u).2.1
  have amountEq : l.gone.original*count d=amount d := ((integer_iff ..).mp a).2
  have le := Nat.mul_le_mul_right (count d) k
  rw [amountEq] at le
  obtain ⟨e,_,i,n,q⟩ := (Risk.exclusion ..).mp m
  have key : failure d l.gone=failed d c := by
    simp only [failure,failed,((finish_iff ..).mp u).2.2.2.1]
  rw [key] at q
  refine ⟨(due ..).mpr ⟨⟨v,le,e,i,n⟩,?_⟩,j⟩
  rw [same,←q]
  simp only [repay,((settle_iff ..).mpr b)]

end Dogma.Plural.ShareBack.Fraction.Insolvent.Rational
