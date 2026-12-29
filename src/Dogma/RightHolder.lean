import Dogma.CessionTrials


set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Cession.Holder

structure Exchange where
  title : Bond
  price : Bond
  deriving DecidableEq, Repr

def describes (r : Right) (m : Move) (x : Exchange) :=
  x.title.key != r.b.key && x.price.key != r.b.key && x.title.key != x.price.key &&
  x.title.deal != r.b.deal && x.title.deal==x.price.deal &&
  x.title.debtor==m.old && x.title.creditor==m.next &&
  x.price.creditor==m.old && x.price.debtor==m.next &&
  x.title.conduct==Mode.doAct && x.title.object==Object.right r.b.key &&
  x.title.units==r.b.units && x.price.conduct==Mode.doAct && decide (0<x.price.units) &&
  match x.price.object with | .money _ => true | _ => false



def sale (xs : List Bond) (r : Right) (e : Event) (t : Moment) (permit : Bool)
    (x : Exchange) := do
  let .agreement a := e.cause | none
  if a.quantity≠r.b.units ∨ !describes r e.move x then none else
  let z ← change r e t permit
  let ys ← portfolio xs r.b .creditor e.move.next
  return (z,ys)

theorem sold (xs r e t permit x z ys) :
    sale xs r e t permit x=some (z,ys) ↔
    (∃ a, e.cause=.agreement a ∧ a.quantity=r.b.units) ∧
      describes r e.move x=true ∧ Change r e t permit z ∧
      portfolio xs r.b .creditor e.move.next=some ys := by
  cases q : e.cause <;> simp [sale,q]
  next a =>
    by_cases w : a.quantity=r.b.units <;> cases f : describes r e.move x <;>
      simp [w,f,Option.bind_eq_some,change_iff,and_assoc]

theorem twoRelations (xs r e t permit x z ys)
    (h : sale xs r e t permit x=some (z,ys)) :
    x.title.object=.right r.b.key ∧ x.title.deal≠r.b.deal ∧ x.title.debtor=r.b.creditor ∧
    x.title.creditor=e.move.next ∧ x.price.creditor=r.b.creditor ∧
    x.price.debtor=e.move.next ∧ z.acquired.b ∈ ys ∧ Content r.b z.acquired.b ∧
    z.acquired.b.debtor=r.b.debtor ∧ z.acquired.b.creditor=e.move.next := by
  obtain ⟨⟨a,ag,size⟩,v,g,k⟩ := (sold ..).mp h
  obtain ⟨_,_,who,_,_,_,_,_,ss⟩ := g
  have same := who.2.2.2.1
  have amt : count r e.cause=r.b.units := by simp [ag,count,size]
  have move := (remains r e.move _ z ss (ceiling ..)).2.2.2.2.2.2 amt
  have u := acquired _ _ _ _ _ k
  simp only [describes,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq,and_assoc] at v
  obtain ⟨_,_,_,diff,_,vendor,buyer,payee,payer,_,object,_⟩ := v
  rw [move]
  exact ⟨object,diff,vendor.trans same.symm,buyer,payee.trans same.symm,payer,u.2.1,u.2.2,rfl,rfl⟩

namespace Test
open Trials
def lot := splitAt (claim 100) m 60
def xs := [lot.prior.b,lot.acquired.b]
def action (r : Right) (n : Nat) : Event :=
  ⟨⟨12,17,7,2,r.b.creditor,8,⟨6,1⟩⟩,.agreement ⟨r.b.creditor,8,true,true,n⟩,some ⟨6,1⟩⟩
def bargain (r : Right) (n : Nat) : Exchange :=
  ⟨⟨10,22,22,.agreement,r.b.creditor,8,.doAct,.right 7,r.b.units⟩,
   ⟨11,22,22,.agreement,8,r.b.creditor,.doAct,.money 1,n⟩⟩
def run (r : Right) (n : Nat) (value := 42) (table := xs) :=
  (sale table r (action r n) ⟨6,2⟩ true (bargain r value)).map (·.2)
def second := [lot.prior.b,{lot.acquired.b with creditor:=8}]
theorem onlyOne :
    run lot.acquired 60=some second ∧ run lot.acquired 60 70=some second ∧
    run lot.prior 40=some [{lot.prior.b with creditor:=8},lot.acquired.b] ∧
    run lot.acquired 100=none ∧ run lot.acquired 60 42 second=none ∧
    run lot.acquired 60 42 (lot.acquired.b::xs)=none ∧
    run lot.acquired 60 42 ({lot.acquired.b with units:=40}::xs)=none ∧
    run lot.acquired 60 42 ({lot.acquired.b with deal:=18}::xs)=
      some ({lot.acquired.b with deal:=18}::second) ∧
    run lot.prior 40 42 second=none ∧
    sale xs lot.acquired (action lot.acquired 60) ⟨6,2⟩ false (bargain lot.acquired 42)=none := by
  repeat' first | apply And.intro | rfl
end Test
end Dogma.Cession.Holder
