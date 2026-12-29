import Dogma.ReservePosition
import Dogma.EarnestRight



set_option autoImplicit false
namespace Dogma.Reserve.Character
open Earnest.Paper (Folder ruling)
open Earnest.Right (Incident)

def applies (x : Folder) (f : File) (c : Key) :=
  let s := x.sale
  let y := x.payment
  s.id==f.pact.deal && s.buyer==f.pact.giver && s.seller==f.pact.holder &&
  y.contract==f.funding.deal && y.payer==f.funding.payer &&
  y.recipient==f.funding.payee && y.sum==f.funding.sent &&
  y.money && f.funding.asset==.money c && y.transferred==f.funding.time

def Same (x : Folder) (f : File) (c : Key) :=
  x.sale.id=f.pact.deal ∧ x.sale.buyer=f.pact.giver ∧ x.sale.seller=f.pact.holder ∧
  x.payment.contract=f.funding.deal ∧ x.payment.payer=f.funding.payer ∧
  x.payment.recipient=f.funding.payee ∧ x.payment.sum=f.funding.sent ∧
  x.payment.money=true ∧ f.funding.asset=.money c ∧ x.payment.transferred=f.funding.time

theorem same_iff (x f c) : applies x f c=true ↔ Same x f c := by
  simp [applies,Same,and_assoc]

theorem amount {x f c} (a : Same x f c) {t} (paid : given f.pact f.funding t=true) :
    Earnest.amount x.sale x.payment t=f.funding.sent := by
  obtain ⟨i,j,k,l,m,n,v,p,_,q⟩ := a
  obtain ⟨_,d,_,s,u,w,_,g,_,h⟩ := (given_iff ..).mp paid
  exact (Earnest.paid x.sale x.payment t _ h).mpr
    ⟨i.trans (l.trans s).symm,(m.trans u).trans j.symm,(n.trans w).trans k.symm,p,
     q.symm ▸ g,by rw [j,k];exact d,v⟩

inductive Reason where | saleDeposit | securityFund
  deriving DecidableEq, Repr

structure Consequence where
  initialPriceLeft : Nat
  retain : Nat
  refund : Nat
  sanction : Nat
  deriving DecidableEq, Repr




def compare (choice : Reason) (x : Folder) (f : File) (c : Key) (b : Incident)
    (t d : Moment) (endAt : Option Moment) : Option Consequence := do
  if !applies x f c then none else
  match choice with
  | .saleDeposit =>
    let y ← Earnest.Right.rights x b t d
    return ⟨x.sale.price-x.payment.sum,y.components.retained,y.components.principal,y.components.separate⟩
  | .securityFund =>
    let z ← dated .automatic .independent f t endAt .none
    return ⟨x.sale.price,z.used,z.back,0⟩

theorem reserve (x f c b t d u y) : compare .securityFund x f c b t d u=some y ↔
    Same x f c ∧ ∃ a, dated .automatic .independent f t u .none=some a ∧
      Consequence.mk x.sale.price a.used a.back 0=y := by
  cases g : applies x f c <;> simp [compare,←same_iff,g,Option.bind_eq_some]

theorem earnest (x f c b t d u y) : compare .saleDeposit x f c b t d u=some y ↔
    Same x f c ∧ ∃ a, Earnest.Right.Due x b t d a ∧
      Consequence.mk (x.sale.price-x.payment.sum) a.components.retained a.components.principal
        a.components.separate=y := by
  cases g : applies x f c <;> simp [compare,←same_iff,g,Option.bind_eq_some,Earnest.Right.bill]

theorem limit {x f c b t d u y} (h : compare .securityFund x f c b t d u=some y) :
    y.initialPriceLeft=x.sale.price ∧ y.sanction=0 ∧
    y.retain+y.refund≤x.payment.sum ∧ y.refund<2*x.payment.sum ∧
    f.due.debtor=x.payment.payer ∧ f.due.creditor=x.payment.recipient := by
  obtain ⟨same,z,issue,rfl⟩ := (reserve ..).mp h
  have ok := ((dated_iff ..).mp issue).2
  obtain ⟨deposit,_,deb,cred,_⟩ := (settlement_iff ..).mp ok
  obtain ⟨_,_,_,_,h1,h2,_,_,_,pos⟩ := (given_iff ..).mp deposit
  obtain ⟨_,_,_,_,p,q,k,_⟩ := same
  have cap := (no_repeat _ _ _ _ _ _ _ ok).2.1
  exact ⟨rfl,rfl,by simp only [k];omega,by simp only [k];omega,
    deb.trans (p.trans h1).symm,cred.trans (q.trans h2).symm⟩

theorem opponent {x f c b t d u y} (h : compare .saleDeposit x f c b t d u=some y)
    (p : b.liable=x.payment.recipient) :
    y.initialPriceLeft=x.sale.price-x.payment.sum ∧
    y.refund=x.payment.sum ∧ y.sanction=x.payment.sum := by
  obtain ⟨_,a,k,rfl⟩ := (earnest ..).mp h
  have v := (Earnest.Right.bill ..).mpr k
  have l := ((Earnest.Paper.earnest ..).mp k.2.1).2.1
  have e := ((Earnest.paid x.sale x.payment t _ l).mp rfl).2.2.2.2.2.2
  obtain ⟨j,diff,facts,_⟩ := Earnest.Right.parties _ _ _ _ _ v
  rcases facts with ⟨_,r,_⟩|⟨_,_,r⟩
  · exact False.elim (diff ((j.trans p).trans r.symm))
  · simp [r,e]

theorem exclusive {x f c b t d u y} (p : b.liable=x.payment.recipient)
    (h : compare .saleDeposit x f c b t d u=some y) :
    compare .securityFund x f c b t d u≠some y := by
  intro k
  have m := opponent h p
  have n := limit k
  omega
end Dogma.Reserve.Character
