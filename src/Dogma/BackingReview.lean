import Dogma.BackingRestitution
set_option autoImplicit false

namespace Dogma.Backing.Return
open Obligations.Security

inductive Reading where | relative | strict | explicitPenalty
  deriving DecidableEq, Repr




def adjust (v : Reading) (p : Debt) (i : Paper) :=
  if p.basis=.contract then i else match v with
  | .relative => {i with penaltyAgreedForRestitution:=i.penaltyAgreedForContract}
  | .strict => {i with effective:=i.effective && i.method==.independentGuarantee}
  | .explicitPenalty => i



structure Certificate where
  named : Bond
  conditions : Paper

def collateral (v : Reading) (a : Lane) (i : Certificate) (t : Moment) (valid : Bool)
    (m : Nat) (d : Moment) (specified : Bond) :=
  if specified=a.terms ∧ i.named=specified then (position a t valid m d).map fun p => (adjust v p i.conditions).backing p
  else none

theorem matched (v a i t valid m d specified z)
    (ok : collateral v a i t valid m d specified=some z) :
    i.named=a.terms ∧ specified=i.named := by
  unfold collateral at ok
  split at ok
  · next h => exact ⟨h.2.trans h.1,h.2.symm⟩
  · contradiction

theorem stay (v : Reading) (a : Lane) (i : Certificate) (t : Moment)
    (m n : Nat) (d : Moment) (specified : Bond) :
    collateral v a i t false m d specified=some (.accessory .restitution n) ↔
    (specified=a.terms ∧ i.named=specified) ∧
    ∃ p : Debt, (Good a t ∧ p.id=a.terms.key ∧ p.debtor=a.terms.debtor ∧
      p.creditor=a.terms.creditor ∧ p.basis=.restitution ∧ p.balance+paid a t=received a t ∧
      p.due=(if d.through t then p.balance else 0)) ∧
    Current (adjust v p i.conditions) p ∧ (adjust v p i.conditions).method≠.independentGuarantee ∧
    0<n ∧ Amount (adjust v p i.conditions) p n := by
  by_cases link : specified=a.terms ∧ i.named=specified
  · rw [and_iff_right link,collateral,if_pos link,Option.map_eq_some']
    simp only [reclaimed,accessory]
    constructor
    · rintro ⟨p,h,k,b,_,c,e⟩;exact ⟨p,h,k,b,c,e⟩
    · rintro ⟨p,h,k,b,c,e⟩;exact ⟨p,h,k,b,h.2.2.2.2.1.symm,c,e⟩
  · simp [collateral,link]

theorem defend (v : Reading) (a : Lane) (i : Certificate) (t : Moment)
    (m n : Nat) (d : Moment)
    (specified : Bond) (ok : collateral v a i t false m d specified=some (.accessory .restitution n)) :
    n+paid a t ≤ received a t ∧ 0<received a t ∧ i.conditions.effective=true ∧ i.conditions.securedId=a.terms.key := by
  obtain ⟨_,p,w,e,_,pos,num⟩ := (stay ..).mp ok
  obtain ⟨eff,id,_⟩ := e
  have le := num.1
  have h := w.2.2.2.2.1
  refine ⟨by omega,by omega,?_⟩
  cases v <;> simp [adjust,h] at eff id
  · exact ⟨eff,id.trans w.2.1⟩
  · exact ⟨eff.1,id.trans w.2.1⟩
  · exact ⟨eff,id.trans w.2.1⟩

theorem noDouble (a : Lane) (t : Moment) (d : Moment) (m : Nat)
    (v : Reading) (i : Certificate) (n : Nat)
    (specified : Bond) (ok : collateral v a i t false m d specified=some (.accessory .restitution n)) :
    result a t false=some ⟨0,received a t-paid a t⟩ ∧ v≠.strict := by
  obtain ⟨_,p,w,e,dep,_⟩ := (stay ..).mp ok
  refine ⟨?_,?_⟩
  · simp [result,(good_iff ..).mpr w.1,paths]
  · intro h
    have k := e.1
    simp [adjust,h,w.2.2.2.2.1] at k dep
    exact dep k.2



theorem prior (a i t m d b n)
    (h : collateral .relative a i t false m d b=some (.accessory .restitution n)) :
    b=a.terms ∧ b.basis=.agreement ∧ i.conditions.recognizes b.key .contract=true := by
  obtain ⟨⟨rfl,_⟩,p,w,e,_⟩ := (stay ..).mp h
  obtain ⟨eff,id,f⟩ := e
  have rest := w.2.2.2.2.1
  have good := w.1.2.2.2.2.1
  have flag : i.conditions.method=.penalty → i.conditions.penaltyAgreedForContract=true := by
    intro pen
    have g := (f (by simp [adjust,rest,pen])).2 rest
    simpa [adjust,rest] using g
  simp [adjust,rest] at eff id
  refine ⟨rfl,good,?_⟩
  by_cases pen : i.conditions.method=.penalty
  · simp [Instrument.recognizes,eff,id,w.2.1,pen,flag pen]
  · simp [Instrument.recognizes,eff,id,w.2.1,pen]

structure Exchange where
  paidPrice : Lane
  deliveredGoods : Lane

def paired (x : Exchange) :=
  let a := x.paidPrice
  let b := x.deliveredGoods
  a.terms.key != b.terms.key && a.terms.deal==b.terms.deal && a.terms.source==b.terms.source &&
    a.terms.creditor==b.terms.debtor && b.terms.creditor==a.terms.debtor &&
    a.deliveries==b.deliveries

def doubleReturn (x : Exchange) (t : Moment) := do
  if !paired x then return ← none
  let p ← result x.paidPrice t false
  let q ← result x.deliveredGoods t false
  return (p.restitute,q.restitute)

theorem two (x : Exchange) (t : Moment) (m n : Nat) :
    doubleReturn x t=some (m,n) ↔
    x.paidPrice.terms.key≠x.deliveredGoods.terms.key ∧
    x.paidPrice.terms.deal=x.deliveredGoods.terms.deal ∧
    x.paidPrice.terms.source=x.deliveredGoods.terms.source ∧
    x.paidPrice.terms.creditor=x.deliveredGoods.terms.debtor ∧
    x.deliveredGoods.terms.creditor=x.paidPrice.terms.debtor ∧
    x.paidPrice.deliveries=x.deliveredGoods.deliveries ∧
    Good x.paidPrice t ∧ Good x.deliveredGoods t ∧
    received x.paidPrice t-paid x.paidPrice t=m ∧
    received x.deliveredGoods t-paid x.deliveredGoods t=n := by
  cases a : admissible x.paidPrice t <;> cases b : admissible x.deliveredGoods t <;>
    cases e : paired x <;> simp [doubleReturn,bind,Option.bind,result,paths,← good_iff,a,b,e]
  · simp [paired] at e
    intro d g h k l j; exact False.elim (e d g h k l j)
  · simp [paired,and_assoc] at e
    simp [e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2]

end Dogma.Backing.Return
