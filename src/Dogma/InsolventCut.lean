import Dogma.InsolventReturn
set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction.Insolvent
open Passive

def loan (d : Case) (n : Nat) : Bond :=
  let f := d.origin.b.file
  ⟨f.key,f.deal,f.source,.recourse,d.openFor,d.origin.payer,.doAct,f.object,n⟩

def file (d : Case) (c : Moment) (n : Nat) : Windup.Book :=
  ⟨loan d n,d.endRecord,stream d.origin c d.openFor d.origin.steps⟩

structure Loss where
  original : Nat
  returned : Nat
  extinguished : Nat
  deriving Repr, DecidableEq

def remitted (d : Case) (c : Moment) := receivedBack d.origin c d.openFor

def finish (d : Case) (c s : Moment) : Option Loss := do
  if !regular d c s then none else
    let stat ← Cash.inspect d.origin d.fullLedger []
    let n ← stat.each.integer
    if remitted d c > n then none else
      let l ← Windup.writeOff (file d c n) .debtor c s d.noSpecial
      return ⟨n,remitted d c,l⟩

theorem finish_iff (d c s r) : finish d c s=some r ↔
    regular d c s=true ∧
    (∃ z,Cash.inspect d.origin d.fullLedger []=some z ∧ z.each.integer=some r.original) ∧
    remitted d c≤r.original ∧ r.returned=remitted d c ∧
    Windup.writeOff (file d c r.original) .debtor c s d.noSpecial=some r.extinguished := by
  cases r with
  | mk n x l =>
    cases g : regular d c s
    · simp [finish,g]
    simp only [finish,g,Bool.not_true,Bool.false_eq_true,if_false,bind,Option.bind_eq_some,true_and]
    constructor
    · rintro ⟨z,h,i,m,q⟩
      split at q
      · contradiction
      next k =>
        simp only [bind,Option.bind_eq_some] at q
        obtain ⟨v,w,y⟩ := q
        cases y
        exact ⟨⟨z,h,m⟩,Nat.le_of_not_gt k,rfl,w⟩
    rintro ⟨⟨z,h,m⟩,p,rfl,j⟩
    refine ⟨z,h,n,m,?_⟩
    rw [if_neg (Nat.not_lt.mpr p)]
    simp only [bind,Option.bind_eq_some]
    exact ⟨l,j,rfl⟩

theorem loss {d c s r} (h : finish d c s=some r) :
    Windup.Closed d.endRecord c s ∧ d.noSpecial=.yes ∧
    r.returned=receivedBack d.origin c d.openFor ∧
    r.returned+r.extinguished=r.original ∧
    ∀ e∈d.origin.steps,0<fromStep d.origin c d.openFor e →
      e.time.earlier d.endRecord.when=true := by
  obtain ⟨_,_,b,g,k⟩ := (finish_iff ..).mp h
  obtain ⟨a,_,u,v,x,j,q⟩ := (Windup.ceased ..).mp k
  have z := (received_iff ..).mpr j
  rw [timely _ _ _ a.2.2] at z
  change units (stream d.origin c d.openFor d.origin.steps)=x at z
  rw [exactSum] at z
  have eq : remitted d c=x := z
  change r.original - x=r.extinguished at q
  refine ⟨u,v,g,?_,?_⟩
  · rw [g,eq,←q]
    exact Nat.add_sub_of_le (eq ▸ b)
  · intro e i m
    have y := (originOf d.origin c d.openFor d.origin.steps (slip d.origin c d.openFor e)).mpr
      ⟨e,i,m,rfl⟩
    exact (a.2.2 _ y).2

theorem noReturn {d c s r} (h : finish d c s=some r) (n : remitted d c=0) :
    r.extinguished=r.original := by
  obtain ⟨_,_,_,a,_⟩ := loss h
  rw [((finish_iff ..).mp h).2.2.2.1,n,Nat.zero_add] at a
  exact a

def failure (d : Case) (r : Loss) : Failure := ⟨d.openFor,r.returned,true⟩

theorem canDivide {d c s r} (h : finish d c s=some r) :
    Risk.Good d.origin (failure d r) ∧
    (share d.origin).integer=some r.original ∧
    (Risk.extra d.origin (failure d r)).total=r.extinguished*(ids d.origin).length := by
  obtain ⟨g,⟨z,b,m⟩,l,e,_⟩ := (finish_iff ..).mp h
  obtain ⟨o,_,ne,p,_⟩ := (facts ..).mp g
  obtain ⟨i,_,_,_,_,rfl⟩ := (Cash.money ..).mp b
  have k : r.original*(ids d.origin).length=d.origin.b.file.face := ((integer_iff ..).mp m).2
  have a := (loss h).2.2.2.1
  have j : r.returned≤r.original := e.symm ▸ l
  have u := Nat.mul_le_mul_right (ids d.origin).length j
  rw [k] at u
  refine ⟨⟨i,o,rfl,p,ne,u⟩,m,?_⟩
  change d.origin.b.file.face-r.returned*(ids d.origin).length=_
  rw [←k,←Nat.mul_sub_right_distrib,←a,Nat.add_sub_cancel_left]
end Dogma.Plural.ShareBack.Fraction.Insolvent
