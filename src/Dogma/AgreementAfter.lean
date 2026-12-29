import Dogma.PactScope
import Dogma.CashObligation





set_option autoImplicit false
namespace Dogma.EndScope.Advance

structure Reference where
  delivery : Obligation
  segment : Segment
  price : Bond
  paid : Item Delivery
  pact : Agreement
  deriving Repr, DecidableEq

def settled (d : Reference) (u : Part) (e : Item Delivery) :=
  d.delivery==u.debt && d.segment==u.units &&
  d.price.deal==u.debt.bond.deal && d.price.key != u.debt.bond.key &&
  d.price.basis==.agreement && u.debt.bond.basis==.agreement &&
  d.price.debtor==u.debt.bond.creditor && d.price.creditor==u.debt.bond.debtor &&
  d.paid==e && Foreign.cashBond d.price && d.price.direct e &&
  e.uid != u.debt.bond.source && e.uid != d.price.source && e.what.units==d.price.units && e.time.earlier d.pact.effective

def Belongs (d : Reference) (u : Part) (e : Item Delivery) :=
  d.delivery=u.debt ∧ d.segment=u.units ∧ d.price.deal=u.debt.bond.deal ∧
  d.price.key≠u.debt.bond.key ∧ d.price.basis=.agreement ∧ u.debt.bond.basis=.agreement ∧
  d.price.debtor=u.debt.bond.creditor ∧ d.price.creditor=u.debt.bond.debtor ∧
  d.paid=e ∧ d.price.conduct=.doAct ∧ (∃ k, d.price.object=.money k) ∧
  Qualifies d.price e ∧ e.uid≠u.debt.bond.source ∧ e.uid≠d.price.source ∧ e.what.units=d.price.units ∧
  e.time.earlier d.pact.effective=true

theorem attached (d u e) : settled d u e=true ↔ Belongs d u e := by
  simp [settled,Belongs,direct_iff,Foreign.cashBond_iff,and_assoc]

def decideReturn (d : Reference) (u : Part) (e : Item Delivery) (t : Moment) (c : After) := do
  if settled d u e then
    let n ← targets d.pact u t
    return (n,agreedEffect d.pact u t c)
  else none

theorem determine (d u e t c n q) :
    decideReturn d u e t c=some (n,q) ↔ Belongs d u e ∧ Changes d.pact u t n ∧
      agreedEffect d.pact u t c=q := by
  by_cases h : Belongs d u e
  · simp [decideReturn,attached,h,bind,Option.bind_eq_some,targets_iff,pure]
    exact ⟨by rintro ⟨_,a,rfl,m⟩; exact ⟨a,m⟩,fun p => ⟨_,p.1,rfl,p.2⟩⟩
  simp [decideReturn,attached,h]

theorem after (d u e t c n q) (h : decideReturn d u e t c=some (n,q)) :
    ∃ w, clauses d.pact u=[((u.debt,u.units),w)] ∧
      ∀ v, q.allows v=true ↔ Constraint {c with terms:=w} true v := by
  obtain ⟨_,ch,rfl⟩ := (determine ..).mp h
  have s := (targets_iff ..).mpr ch
  obtain ⟨w,k⟩ := (oneClause ..).mp ch.1
  refine ⟨w,k,fun v => ?_⟩
  rw [agreedEffect_iff,s,k]
  rfl

theorem noEffectChange (d u e t c n q) (h : decideReturn d u e t c=some (n,q)) (c' : After) :
    decideReturn d u e t c'=some (n,agreedEffect d.pact u t c') := by
  obtain ⟨f,g,_⟩ := (determine ..).mp h
  exact (determine ..).mpr ⟨f,g,rfl⟩

end Dogma.EndScope.Advance
