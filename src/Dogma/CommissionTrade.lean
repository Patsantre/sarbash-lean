import Dogma.StatutoryDebtTests
set_option autoImplicit false
namespace Dogma.ByLaw

def contractPair (a : Order) (p w : Bond) :=
  separate a p && separate a w && p.basis==.agreement && w.basis==.agreement &&
    p.deal==a.deal && w.deal==a.deal && p.source==w.source && p.key != w.key &&
    p.creditor==a.agent && w.debtor==a.agent && p.debtor==w.creditor

def Pair (a : Order) (p w : Bond) :=
  Separate a p ∧ Separate a w ∧ p.basis=.agreement ∧ w.basis=.agreement ∧
    p.deal=a.deal ∧ w.deal=a.deal ∧ p.source=w.source ∧ p.key≠w.key ∧
    p.creditor=a.agent ∧ w.debtor=a.agent ∧ p.debtor=w.creditor

theorem contractPair_iff (a p w) : contractPair a p w=true ↔ Pair a p w := by
  simp [contractPair,Pair,separate_iff,and_assoc]

def trade (a : Order) (p w : Bond) (r s : Reason) : Option (Bond × Bond) := do
  if contractPair a p w then
    let right ← applyTo a p r
    let duty ← applyTo a w s
    return (right,duty)
  else none

theorem transferred (a p w r s) :
    trade a p w r s=some (Cession.replace p .creditor a.principal,
      Cession.replace w .debtor a.principal) ↔
    Pair a p w ∧ a.insolvency=.yes ∧ a.inHisInterest=.yes ∧ a.follows=.yes := by
  rw [←contractPair_iff]
  cases d : contractPair a p w
  · simp [trade,d]
  obtain ⟨h,i,f,g,k,l,_,_,x,y,_⟩ := (contractPair_iff ..).mp d
  have equivalence := both_iff a p w r h i x y k l
    ((transaction_iff p).mpr (.inl f)) ((transaction_iff w).mpr (.inl g))
  have eq : applyTo a w s=applyTo a w r := rfl
  simp only [trade,d,if_true,eq,true_and,←equivalence]
  cases applyTo a p r <;> cases applyTo a w r <;> simp

namespace Tests
theorem noOtherCause :
    trade insolvent price work .maintainRisk .mitigateRisk =
      some ({price with creditor:=7},{work with debtor:=7}) ∧
    effect insolvent {price with basis:=.injury} .maintainRisk=.kept ∧
    trade insolvent {price with basis:=.injury} work .maintainRisk .maintainRisk=none ∧
    trade insolvent price {work with creditor:=9} .maintainRisk .maintainRisk=none ∧
    trade insolvent price {work with source:=4} .maintainRisk .maintainRisk=none ∧
    trade insolvent price {work with key:=1} .maintainRisk .maintainRisk=none ∧
    trade {insolvent with follows:=.no} price work .avoidDistortion .maintainRisk=
      some (price,work) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.ByLaw
