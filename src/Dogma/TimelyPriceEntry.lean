import Dogma.TimelyPriceBook
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Cession.Bargains.PriceTime
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain

structure Report where
  sale : Data
  decision : Result
  sheet : Extract

def produce (b : Sale) (cut seen : Stamp) (d : Data) (z : Result) :=
  match (input b z).atTime cut seen with
  | .ok a =>
    if a.ground=Ground.binding d.signed ∧ a.consideration=some (collected d) then some a else none
  | .error _ => none

def calculate (b : Sale) (cut seen : Stamp) (v : Clause) : Option Report := do
  let d ← prepare b cut seen
  let z := clock v d cut
  let a ← produce b cut seen d z
  return ⟨d,z,a⟩

def Explains (b : Sale) (cut seen : Stamp) (v : Clause) (r : Report) :=
  Verified b cut seen r.sale ∧
  Effect v r.sale.due cut r.sale.price r.sale.rows r.decision ∧
  (input b r.decision).atTime cut seen=.ok r.sheet ∧
  r.sheet.ground=.binding r.sale.signed ∧ r.sheet.consideration=some (collected r.sale)

theorem produce_iff (b cut seen d z a) :
    produce b cut seen d z=some a ↔
    (input b z).atTime cut seen=.ok a ∧
    a.ground=.binding d.signed ∧ a.consideration=some (collected d) := by
  unfold produce
  cases e : (input b z).atTime cut seen with
  | error => simp
  | ok s =>
    simp only [Except.ok.injEq]
    split
    · rename_i h
      constructor
      · intro u; cases u; exact ⟨rfl,h⟩
      · rintro ⟨rfl,_⟩; rfl
    · rename_i h
      constructor
      · intro u; contradiction
      · rintro ⟨rfl,k⟩; contradiction

theorem calculate_iff (b cut seen v r) :
    calculate b cut seen v=some r ↔ Explains b cut seen v r := by
  simp only [calculate,bind,pure,Option.bind_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨d,g,p,h,rfl⟩
    exact ⟨(prepare_iff ..).mp g,(time_iff _ _ _ _ _ _ g).mp rfl,(produce_iff ..).mp h⟩
  · rintro ⟨d,h,k⟩
    have g := (prepare_iff ..).mpr d
    have a := (time_iff _ _ _ _ _ _ g).mpr h
    exact ⟨_,g,_,by rw [a]; exact (produce_iff ..).mpr k,by rw [a]⟩

theorem oldAnswer (b cut seen r) (ok : calculate b cut seen .onPayment=some r) :
    b.atTime cut seen=.ok r.sheet := by
  obtain ⟨_,cause,q,_⟩ := (calculate_iff ..).mp ok
  cases k : r.decision <;> simp [k,input,Effect] at cause q <;> exact q

theorem samePrice (b cut seen p q)
    (h : calculate b cut seen .onPayment=some p)
    (j : calculate b cut seen .byDeadline=some q) :
    p.sale=q.sale ∧ p.sheet.ground=q.sheet.ground ∧ p.sheet.consideration=q.sheet.consideration ∧
    (p.decision≠q.decision ↔
      (amount p.sale.rows<p.sale.price ∧ cut.before p.sale.due=false) ∨
      ∃ t, Crossing p.sale.price 0 p.sale.rows t ∧ p.sale.due.before t=true) := by
  obtain ⟨a,d,_,g,n⟩ := (calculate_iff ..).mp h
  obtain ⟨e,f,_,s,u⟩ := (calculate_iff ..).mp j
  have v := (prepare_iff ..).mpr a
  have w := (prepare_iff ..).mpr e
  have k := Option.some.inj (v.symm.trans w)
  have left := (time_iff _ _ _ _ _ _ v).mpr d
  have right := (time_iff _ _ _ _ _ _ w).mpr f
  have pos := a.2.2.2.2.2.1
  have enough : amount p.sale.rows<p.sale.price ↔ threshold p.sale.price 0 p.sale.rows=none :=
    by simpa using (short_iff _ _ _ pos).symm
  simp only [←k] at right s u
  exact ⟨k,g.trans s.symm,n.trans u.symm,by
    rw [←left,←right,changed,enough]
    simp only [←first_iff _ _ _ _ pos]⟩

theorem late (b cut seen r t) (ok : calculate b cut seen .byDeadline=some r)
    (p : Crossing r.sale.price 0 r.sale.rows t) (delay : r.sale.due.before t=true) :
    r.decision=.missed ∧ r.sheet.consideration=some (collected r.sale) ∧
    (collected r.sale).balance=some 0 ∧
    ∀ k, (input b r.decision).contract.release b.facts k r.sale.signed cut seen (collected r.sale)=
      .ok ⟨.contract,.awaitingCondition⟩ := by
  obtain ⟨a,d,_,_,n⟩ := (calculate_iff ..).mp ok
  have v := (prepare_iff ..).mpr a
  have pos := a.2.2.2.2.2.1
  have y := (first_iff _ _ _ _ pos).mpr p
  have h := (time_iff _ _ _ _ _ _ v).mpr d
  have z : r.decision=.missed := by rw [←h]; simp [clock,test,y,delay]
  have full : r.sale.price ≤ amount r.sale.rows := by
    have small := short_iff _ _ r.sale.rows pos
    rw [y] at small
    simp at small
    exact small
  refine ⟨z,n,by simp [collected,Consideration.balance,Nat.sub_eq_zero_of_le full],?_⟩
  intro k
  rw [z]; exact hold _ _ _ _ _ _ a.2.2.2.1

end Dogma.Cession.Bargains.PriceTime
