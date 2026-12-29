import Dogma.BackingFlows
set_option autoImplicit false
namespace Dogma.Backing.Carry
open Obligations.Security

structure Source where
  terms : Bool
  statutory : Bool
  providerAssented : Bool
  bindingByLaw : Bool
  deriving DecidableEq, Repr
structure File where
  main : Relation
  next : Bond
  providerKey : Key
  nextId : Key
  source : Source
  termsAccepted : Bool
  date : Moment
  reserved : Nat
  deriving DecidableEq

def continueWith (a : File) :=
  let s := a.source
  a.providerKey==a.main.provider && a.nextId==a.next.key &&
    ((s.terms && s.providerAssented) || (s.statutory && s.bindingByLaw))

theorem continue_iff (a : File) :
    continueWith a=true ↔
    a.providerKey=a.main.provider ∧ a.nextId=a.next.key ∧
      ((a.source.terms=true ∧ a.source.providerAssented=true) ∨
       (a.source.statutory=true ∧ a.source.bindingByLaw=true)) := by
  simp [continueWith,Bool.and_eq_true,Bool.or_eq_true,and_assoc]

def exchange (a : File) :=
  let b := a.main.main
  attaches a.main && a.main.method== .securityPayment && a.main.provider==b.debtor && a.termsAccepted &&
  b.debtor==a.next.debtor && b.creditor==a.next.creditor &&
  b.key != a.next.key && b.conduct== .doAct && a.next.conduct== .doAct &&
  decide (0<b.units ∧ 0<a.next.units) &&
  (match b.object with | .money _ => true | _ => false) &&
  (match a.next.object with | .work _ => true | _ => false)

def Replacement (a : File) :=
  let b := a.main.main
  Tied a.main ∧ a.main.method=.securityPayment ∧ a.main.provider=b.debtor ∧ a.termsAccepted=true ∧
  b.debtor=a.next.debtor ∧ b.creditor=a.next.creditor ∧ b.key≠a.next.key ∧
  b.conduct=.doAct ∧ a.next.conduct=.doAct ∧ 0<b.units ∧ 0<a.next.units ∧
  (∃ k, b.object=.money k) ∧ ∃ j, a.next.object=.work j

theorem exchange_iff (a : File) :
    exchange a=true ↔ Replacement a := by
  have m (o : Object) : (match o with | .money _ => true | _ => false)=true ↔
      ∃ k, o=.money k := by cases o <;> simp
  have w (o : Object) : (match o with | .work _ => true | _ => false)=true ↔
      ∃ k, o=.work k := by cases o <;> simp
  simp only [exchange,Replacement,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,attaches_iff,
    decide_eq_true_eq,m,w,and_assoc]

def newPlan (a : File) : RepairNovation Person Key :=
  ⟨a.main.main.debtor,a.main.main.creditor,a.next.key,a.main.main.units,
   a.reserved,a.date.day,continueWith a⟩

structure Loss where
  work : Key
  deal : Deal
  dueTo : Person
  against : Person
  onDate : Moment
  caused : Bool
  amount : Nat
  deriving DecidableEq, Repr
def tied (a : File) (x : Loss) (t : Moment) :=
  x.work==a.next.key && x.deal==a.next.deal && x.dueTo==a.next.creditor &&
  x.against==a.next.debtor && x.onDate.inside a.date t && x.caused

def accounts (a : File) (x : Loss) (t : Moment) (ended : Bool) :=
  if exchange a && tied a x t then
    some ((newPlan a).accounts t.day
      (if ended then .endedWithLoss x.amount else .ongoingWithLoss x.amount))
  else none

theorem accounts_iff (a : File) (x : Loss) (t : Moment) (ended : Bool)
    (r : RepairAccounts Person Key) :
    accounts a x t ended=some r ↔ Replacement a ∧
      x.work=a.next.key ∧ x.deal=a.next.deal ∧ x.dueTo=a.next.creditor ∧
      x.against=a.next.debtor ∧ a.date.through x.onDate=true ∧ x.onDate.through t=true ∧
      x.caused=true ∧ r=(newPlan a).accounts t.day
        (if ended then .endedWithLoss x.amount else .ongoingWithLoss x.amount) := by
  simp [accounts,exchange_iff,tied,Moment.inside,Bool.and_eq_true,and_assoc]
  intro _ _ _ _ _ _ _ _; exact eq_comm

theorem used (a : File) (x : Loss) (t : Moment) (ended : Bool)
    (r : RepairAccounts Person Key) (ok : accounts a x t ended=some r) :
    r.rentClaim=none ∧ r.held+r.creditedToLoss+r.refundable=a.reserved ∧
    r.creditedToLoss=(if continueWith a then min a.reserved x.amount else 0) ∧
    (ended=true → r.held=0) ∧ (ended=false → r.repairDuty.isSome=true) := by
  obtain ⟨_,_,_,_,_,p,q,_,rfl⟩ := (accounts_iff ..).mp ok
  simp only [Moment.through_iff] at p q
  have after : ¬ t.day < a.date.day := by omega
  cases ended <;> cases h : continueWith a <;>
    simp [RepairNovation.accounts,newPlan,draw,h,after] <;> omega

theorem singleLoss (a : File) (x : Loss) (t u : Moment)
    (r q : RepairAccounts Person Key) (early : accounts a x t false=some r)
    (late : accounts a x u true=some q) :
    q.creditedToLoss=r.creditedToLoss ∧ q.refundable+r.creditedToLoss=a.reserved := by
  have h := used _ _ _ _ _ early
  have k := used _ _ _ _ _ late
  have w := k.2.2.2.1 rfl
  omega

theorem sameProvider (a x t ended r) (h : accounts a x t ended=some r) :
    a.main.provider=x.against := by
  obtain ⟨rep,_,_,_,who,_⟩ := (accounts_iff ..).mp h
  exact rep.2.2.1.trans (rep.2.2.2.2.1.trans who.symm)

end Dogma.Backing.Carry
