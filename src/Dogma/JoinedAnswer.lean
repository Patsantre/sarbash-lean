import Dogma.JoinedCounter
set_option autoImplicit false

namespace Dogma.Joined

structure Answer where
  holder : Person
  receivedMoney : Nat
  credited : Nat
  cashLeft : Nat
  cashInsured : Nat
  ifServed : Nat
  used : Nat
  outstanding : Nat
  counterLeft : Nat
  secured : Nat
  terminated : Nat
  principalLeft : Nat
  preserved : Nat
  counterTerminated : Nat
  counterAfter : Nat
  deriving Repr, DecidableEq

namespace Events





def Result (f : Events) (p : Plan) (a : Answer) :=
  a.holder=f.sale.buyer ∧ a.receivedMoney=f.cash.what.units ∧
  Credited f a.credited ∧ a.cashLeft+a.credited=f.principal.amount ∧
  (∃ free backed, free=min (f.principal.amount-f.security.limit) a.credited ∧
      free+backed=a.credited ∧ a.cashInsured+backed=f.security.limit) ∧
  Extent (f.Rule p (f.proposed p) f.testAt) a.cashLeft f.other.amount f.other.amount a.ifServed ∧
  Extent (f.Rule p f.letter f.testAt) a.cashLeft f.other.amount f.letter.what.amount a.used ∧
  a.outstanding+a.used=a.cashLeft ∧ a.counterLeft+a.used=f.other.amount ∧
  Priority p.toward a.cashLeft a.cashInsured a.used a.secured ∧
  a.terminated=a.outstanding ∧ a.principalLeft+a.terminated=a.outstanding ∧
  ((InTime f ∧ a.preserved≤a.secured ∧ a.preserved≤f.court.amount ∧
      (a.preserved=a.secured ∨ a.preserved=f.court.amount)) ∨
      (¬InTime f ∧ a.preserved=0)) ∧
  a.counterTerminated=a.counterLeft ∧ a.counterAfter+a.counterTerminated=a.counterLeft

def calculateUnchecked (f : Events) (p : Plan) : Answer :=
  ⟨f.residual.acquired.b.creditor,f.cash.what.units,f.paid,f.afterCash,f.cashCover,
    f.possible p,f.actual p,f.remainder p,f.other.amount-f.actual p,f.cover p,
    (Windup.writeOff (f.closingBook p) .debtor f.closing.when f.observed f.noSuccessor).getD 0,
    0,f.saved p,(f.ending p).getD 0,0⟩

theorem sound (f : Events) (h : f.Admissible) (p : Plan) :
    f.Result p (f.calculateUnchecked p) := by
  have l := f.debitLimit p f.letter
  have g := (f.finish h p).1
  refine ⟨rfl,rfl,(paid_iff f h _).mp rfl,f.residual_face.1,(cashCover_iff f h _).mp rfl,
    (f.legalAmount h p (f.proposed p) _).mp rfl,(f.legalAmount h p f.letter _).mp rfl,
    Nat.sub_add_cancel l.1,Nat.sub_add_cancel l.2.1,(f.cover_exact h p _).mp rfl,?_,?_,
    (f.saved_iff p _).mp rfl,?_,?_⟩ <;> simp [calculateUnchecked,g,f.anotherSide h p]

theorem complete (f : Events) (h : f.Admissible) (p : Plan) (a : Answer)
    (ok : f.Result p a) : f.calculateUnchecked p=a := by
  obtain ⟨holder,got,pay,cash,back,opt,net,left,other,sec,term,zero,surv,cterm,cafter⟩ := ok
  have own := (paid_iff f h _).mpr pay
  have amt : f.afterCash+f.paid=f.principal.amount := f.residual_face.1
  have ca : f.afterCash=a.cashLeft := by omega
  rw [←own] at back
  have v := (cashCover_iff f h _).mpr back
  rw [←ca] at opt net sec
  have alt : f.possible p=a.ifServed := (f.legalAmount h p (f.proposed p) _).mpr opt
  have effect : f.actual p=a.used := (f.legalAmount h p f.letter _).mpr net
  rw [←v,←effect] at sec
  have c := (f.cover_exact h p _).mpr sec
  rw [←c] at surv
  have s := (f.saved_iff p _).mpr surv
  have out : f.remainder p=a.outstanding := by unfold remainder;omega
  have ct : f.other.amount-f.actual p=a.counterLeft := by omega
  have endIs : a.principalLeft=0 := by omega
  have pr : f.residual.acquired.b.creditor=a.holder := holder.symm
  have endEq :
      (Windup.writeOff (f.closingBook p) .debtor f.closing.when f.observed f.noSuccessor).getD 0 =
      a.terminated := by rw [(f.finish h p).1,Option.getD_some,out,term]
  have z : a.counterAfter=0 := by omega
  have cq : (f.ending p).getD 0=a.counterTerminated := by
    rw [f.anotherSide h,Option.getD_some,ct,cterm]
  rw [calculateUnchecked,cq,pr,←got,own,ca,v,alt,ct,effect,out,c,endEq,s]
  cases a
  simp only at endIs z
  subst_vars
  rfl

theorem exact (f : Events) (h : f.Admissible) (p : Plan) (a : Answer) :
    f.calculateUnchecked p=a ↔ f.Result p a := by
  constructor
  · rintro rfl; exact sound f h p
  · exact complete f h p a
end Events
end Dogma.Joined
