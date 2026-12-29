import Dogma.ImpedimentFate
import Dogma.CreditorHarm
set_option autoImplicit false
namespace Dogma.Impediment.Price



inductive Agency where | loading | accepting
  deriving Repr, DecidableEq
structure Action where
  representative : Redress.Cooperate.Agent
  empoweredToAccept : Bool
  event : Moment
  caused : Bool
  atFault : Bool
  deriving Repr, DecidableEq

def charge (v : Agency) (e : Loss) (a : Action) :=
  Redress.Cooperate.related e.b a.representative && a.event==e.when && a.caused && a.atFault &&
    (v== .loading || a.empoweredToAccept)

def Imputed (v : Agency) (e : Loss) (a : Action) :=
  let h := a.representative
  h.byWhom=e.b.creditor ∧ h.deal=e.b.deal ∧ h.debt=e.b.key ∧ h.implicated=true ∧
  h.who≠e.b.creditor ∧ h.who≠e.b.debtor ∧ a.event=e.when ∧ a.caused=true ∧ a.atFault=true ∧
  (v=.loading ∨ a.empoweredToAccept=true)

theorem agency (v e a) : charge v e a=true ↔ Imputed v e a := by
  simp [Imputed,charge,Redress.Cooperate.related,and_assoc]

theorem different (e a) :
    charge .loading e a≠charge .accepting e a ↔
      Imputed .loading e a ∧ a.empoweredToAccept=false := by
  rw [←agency]
  cases h : a.empoweredToAccept <;> simp [charge,h,and_assoc]

structure Sale where
  owed : Origin
  counter : Bond
  title : Option Moment
  paid : List (Item Delivery)
  deriving Repr, DecidableEq

def paired (a : Sale) :=
  let b := a.owed.b
  let c := a.counter
  b.units==1 && decide (0<c.units) && b.basis==.agreement && c.basis==.agreement && b.source==c.source &&
    b.key != c.key && b.deal==c.deal && b.debtor != b.creditor &&
    b.debtor==c.creditor && b.creditor==c.debtor &&
    b.conduct== .doAct && c.conduct== .doAct &&
    (match b.object with | .thing _ => true | _ => false) &&
    (match c.object with | .money _ => true | _ => false)

def Pair (a : Sale) :=
  let b := a.owed.b
  let c := a.counter
  b.units=1 ∧ 0<c.units ∧ b.basis=.agreement ∧ c.basis=.agreement ∧ b.source=c.source ∧
    b.key≠c.key ∧ b.deal=c.deal ∧ b.debtor≠b.creditor ∧ b.debtor=c.creditor ∧
    b.creditor=c.debtor ∧ b.conduct=.doAct ∧ c.conduct=.doAct ∧
    (∃ k,b.object=.thing k) ∧ (∃ q,c.object=.money q)

theorem relation (a) : paired a=true ↔ Pair a := by
  have y (x : Object) : (match x with | .thing _ => true | _ => false)=true ↔
      ∃ k,x=.thing k := by cases x <;> simp
  have m (x : Object) : (match x with | .money _ => true | _ => false)=true ↔
      ∃ k,x=.money k := by cases x <;> simp
  simp only [Pair,paired,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,y,m,and_assoc]

def earlier (a : Sale) (e : Loss) :=
  a.paid.filter fun z => a.owed.formed.through z.time && z.time.earlier e.when

def receipts (a : Sale) (e : Loss) := balance a.counter e.when (earlier a e)

theorem paid (a e x) :
    receipts a e=x ↔ ∃ n, Received a.counter e.when (earlier a e) n ∧ Balances a.counter.units n x :=
  balance_iff ..

def applies (a : Sale) (e : Loss) (t : Moment) :=
  paired a && Trace.ordered a.paid && a.owed.formed.through t && !blocked a.owed.initial &&
    later a.owed e t && a.title.isNone

def Domain (a : Sale) (e : Loss) (t : Moment) :=
  Pair a ∧ Trace.Admissible a.paid ∧ Main a.owed t ∧ Later a.owed e t ∧
    a.title=none

theorem domain (a e t) : applies a e t=true ↔ Domain a e t := by
  cases h : a.title <;> simp [applies,Domain,relation,Trace.ordered_iff,Main,afterwards,
    h,Option.any,and_assoc]

inductive Reason where | specificFault | anyLoss deriving Repr, DecidableEq
def barred (v : Reason) (a : Sale) (e : Loss) (t : Moment) (x : Risk) :=
  if applies a e t && (v== .anyLoss || x.faultByCreditor) then
    (receipts a e).credited else 0


def ascertain (v : Reason) (a : Sale) (e : Loss) (t : Moment) (x : Risk) :=
  if applies a e t then some (barred v a e t x) else none

theorem calculated (v a e t x n) :
    ascertain v a e t x=some n ↔ Domain a e t ∧
      (if v=.anyLoss ∨ x.faultByCreditor=true then (receipts a e).credited else 0)=n := by
  rw [← domain]
  cases u : applies a e t <;> cases v <;> cases h : x.faultByCreditor <;>
    simp [ascertain,barred,u,h]

theorem amount (v a e t x n) (h : 0<n) :
    barred v a e t x=n ↔ Domain a e t ∧ (v=.anyLoss ∨ x.faultByCreditor=true) ∧
      (receipts a e).credited=n := by
  rw [←domain];cases k : applies a e t <;> cases v <;> cases d : x.faultByCreditor <;>
    simp [barred,k,d] <;> omega

theorem single (v a e t x n) (g : barred v a e t x=n) (h : 0<n) :
    a.owed.b.units=1 ∧ 0<a.counter.units ∧ a.owed.b.source=a.counter.source ∧
    a.title=none ∧ e.b=a.owed.b := by
  obtain ⟨⟨⟨u,w,_,_,k,_⟩,_,_,l,j⟩,_⟩ := (amount _ _ _ _ _ _ h).mp g
  exact ⟨u,w,k,j,l.1⟩

def refund (a : Sale) (e : Loss) (t : Moment) (x : Risk) (endsPrice buyerRisk : Bool) :=
  if applies a e t && endsPrice && !buyerRisk then
    (receipts a e).credited-barred .specificFault a e t x else 0

theorem repayment (a e t x q r n) (h : 0<n) :
    refund a e t x q r=n ↔ Domain a e t ∧ q=true ∧ r=false ∧
    x.faultByCreditor=false ∧ (receipts a e).credited=n := by
  rw [←domain];cases k : applies a e t <;> cases q <;> cases r <;>
    cases d : x.faultByCreditor <;> simp [refund,barred,k,d] <;> omega

theorem limit (a e t x q r) :
    (barred .specificFault a e t x=0 ∨ refund a e t x q r=0) ∧
    barred .specificFault a e t x+refund a e t x q r≤a.counter.units := by
  have k := ((settle_iff a.counter.units (volume a.counter e.when (earlier a e)) _).mp rfl).1
  change (receipts a e).credited+(receipts a e).openAmount=a.counter.units at k
  unfold refund barred
  split <;> split <;> omega
end Dogma.Impediment.Price
