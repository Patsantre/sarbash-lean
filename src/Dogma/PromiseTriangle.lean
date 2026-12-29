import Dogma.BackingSchedule




set_option autoImplicit false
namespace Dogma.Personal.Promise.Triangle
open Backing.Schedule (Plan answer)
open Receipts (View)

structure Clause where
  deed : Key
  principal : Bond
  goods : Bond
  first : Moment
  installment : Nat
  last : Moment
  third : Person
  limit : Option Nat
  consideration : Nat
  formation : Moment
  deriving Repr, DecidableEq

structure Signature where
  who : Person
  terms : Clause
  date : Moment
  deriving Repr, DecidableEq

structure Writing where
  beneficiary : Signature
  giver : Signature
  motive : Motive
  side : Option Fee
  deriving Repr, DecidableEq

def basis (o : Writing) := o.beneficiary.terms

def matchesPrice (b : Clause) (p : Plan) :=
  b.principal==p.price && b.goods==p.goods && b.first==p.first &&
  b.installment==p.part && b.last==p.last

def last (a b : Moment) := if a.earlier b then b else a
def date (o : Writing) := last o.beneficiary.date o.giver.date

theorem through (a b t) : (last a b).through t=true ↔
    a.through t=true ∧ b.through t=true := by
  simp only [last,Moment.through_iff,Moment.before_iff]
  split <;> omega

theorem opposite (a b) : last a b=last b a := by
  cases a;cases b
  simp only [last,Moment.before_iff]
  split <;> split <;> simp <;> omega

def signed (o : Writing) (p : Plan) :=
  let b := basis o
  matchesPrice b p && b==o.giver.terms && o.beneficiary.who==p.price.creditor &&
  o.giver.who==b.third && distinct p.price.debtor p.price.creditor b.third &&
  b.formation==p.contract.concluded && (date o).through p.contract.concluded &&
  b.deed != p.price.key && b.deed != p.goods.key && b.consideration==0 &&
  (b.limit.getD 1 != 0)

def instrument (o : Writing) : Instrument :=
  let b := basis o
  {id:=b.deed,creditor:=b.principal.creditor,debtor:=b.principal.debtor,
    surety:=b.third,formation:=.writtenAgreement,scope:=.specified b.principal.key,
    effectiveFrom:=(date o).day,totalPaymentLimit:=b.limit}


def clause (o : Writing) : Cover :=
  ⟨instrument o,.keys [(basis o).principal.key],[(basis o).principal],[],date o,0⟩

def review (o : Writing) (p : Plan) (t : Moment) :=
  if signed o p then answer p (clause o) t else none

def exchange (o : Writing) :=
  {o with beneficiary:={o.beneficiary with date:=o.giver.date},giver:={o.giver with date:=o.beneficiary.date}}

theorem swapped (o p t) : review (exchange o) p t=review o p t := by
  have h : date (exchange o)=date o := opposite ..
  simp [review,signed,clause,instrument,h]
  rfl

def fee (o : Writing) := o.side.map (extra (instrument o))

theorem motives (o p t m x) :
    review {o with motive:=m,side:=x} p t=review o p t := rfl

theorem agreement (o p t b z) (h : review o p t=some (b,z)) :
    (basis o)=o.giver.terms ∧ o.beneficiary.who=p.price.creditor ∧
    o.giver.who=(basis o).third ∧ o.giver.who≠p.price.debtor ∧
    o.giver.who≠o.beneficiary.who ∧ (basis o).consideration=0 ∧
    (basis o).principal=p.price ∧ (date o).through p.contract.concluded=true := by
  unfold review at h
  split at h
  · rename_i q
    simp only [signed,matchesPrice,distinct,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at q
    obtain ⟨j,_,_,_,_,g,d,i,s,v,_,_,u,_,_,n,_⟩ := q
    exact ⟨g,d,i,i ▸ Ne.symm s,by rw [i,d];exact Ne.symm v,n,j,u⟩
  contradiction

theorem own (o p t b z r) (h : review o p t=some (b,z)) (q : z.request=some r) :
    b=false ∧ r.k=o.beneficiary.who ∧ r.p=o.giver.who ∧
    r.p≠p.price.debtor ∧ r.k≠r.p ∧ r.instrument=(basis o).deed ∧
    r.principal=p.price.key ∧ r.asset=.money p.currency ∧
    ∃ n, Received p.price t p.paid n ∧ n<p.price.units ∧
      0<r.qty ∧ r.qty=min (p.price.units-n) ((basis o).limit.getD (p.price.units-n)) := by
  obtain ⟨_,a,k,u,v,_,j,_⟩ := agreement _ _ _ _ _ h
  unfold review at h
  split at h <;> try contradiction
  have m := (Backing.Schedule.remaining _ _ _ _ _ h _ q).1
  obtain ⟨_,s,_⟩ := (Backing.Schedule.result ..).mp h
  obtain ⟨n,pay,_,low,pos,rfl⟩ := (Receipts.stillDue _ _ _ _ _ _ _ s).mp q
  refine ⟨m,?_,k.symm,by rw [k] at u;exact u,?_,rfl,rfl,rfl,n,pay,low,pos,?_⟩
  · change (basis o).principal.creditor=o.beneficiary.who
    rw [a,j]
  · change (basis o).principal.creditor≠(basis o).third
    rw [j,← a,← k];exact Ne.symm v
  change min _ (((basis o).limit.map (·-0)).getD _) = _
  simp [Backing.Schedule.file]

structure Estate where
  ownedBy : Person
  currency : Key
  available : Nat
  deriving DecidableEq, Repr

def source (e : Estate) (r : Suit) :=
  if e.ownedBy==r.p && r.asset==.money e.currency then some (min e.available r.qty) else none

theorem personal (e r n) : source e r=some n ↔
    e.ownedBy=r.p ∧ r.asset=.money e.currency ∧ n=min e.available r.qty := by
  unfold source
  split <;> rename_i h <;> simp only [Bool.and_eq_true,beq_iff_eq] at h
  · simp [h.1,h.2,eq_comm]
  exact iff_of_false (by intro h;contradiction) (fun u => h ⟨u.1,u.2.1⟩)
end Dogma.Personal.Promise.Triangle
