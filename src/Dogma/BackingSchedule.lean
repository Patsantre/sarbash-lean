import Dogma.PromiseReceipts
import Dogma.BackingEnd



set_option autoImplicit false
namespace Dogma.Backing.Schedule
open Personal.Promise
open Personal.Promise.Receipts



structure Page where
  version : Nat
  terms : Sale.Terms
  first : Moment
  part : Nat
  last : Moment
  deriving Repr, DecidableEq

structure Signed where
  byParty : Person
  contents : Page
  deriving Repr, DecidableEq

structure Plan where
  price : Bond
  currency : Key
  goods : Bond
  unit : Key
  delivered : Item Delivery
  first : Moment
  part : Nat
  last : Moment
  paid : List (Item Delivery)
  contract : Sale.Terms
  signatures : Origin.Assembly
  sellerCopy : Signed
  buyerCopy : Signed
  deriving Repr, DecidableEq

def text (p : Plan) : Page := ⟨p.signatures.draft,p.contract,p.first,p.part,p.last⟩

def attached (p : Plan) :=
  p.sellerCopy == Signed.mk p.contract.seller (text p) &&
  p.buyerCopy == Signed.mk p.contract.buyer (text p)

def record (p : Plan) (t : Moment) : Sale.DealFile :=
  ⟨p.contract,p.signatures,p.delivered::p.paid,t⟩

def order (p : Plan) (t : Moment) :=
  p.price.basis==.agreement && p.goods.basis==.agreement &&
  p.goods.key != p.price.key && p.goods.deal==p.price.deal &&
  p.goods.debtor==p.price.creditor && p.goods.creditor==p.price.debtor &&
  p.goods.object==.thing p.unit && p.goods.conduct==.doAct && p.goods.direct p.delivered &&
  p.delivered.what.units==p.goods.units && decide (0<p.goods.units) &&
  p.delivered.time.earlier p.first && p.first.earlier p.last && p.last.earlier t &&
  decide (0<p.part ∧ p.part<p.price.units) && Trace.ordered (p.delivered::p.paid) &&
  p.price==Sale.fee p.contract && p.goods==Sale.transfer p.contract &&
  p.contract.concluded.earlier p.delivered.time && Sale.admitted (record p t) && attached p

theorem joined (p t) (h : order p t=true) :
    p.price=Sale.fee p.contract ∧ p.goods=Sale.transfer p.contract ∧
    p.contract.concluded.earlier p.delivered.time=true ∧ Sale.InScope (record p t) ∧
    p.price.source=p.goods.source := by
  simp only [order,Bool.and_eq_true,beq_iff_eq,Sale.admission] at h
  obtain ⟨⟨⟨⟨⟨_,f⟩,g⟩,q⟩,j⟩,_⟩ := h
  exact ⟨f,g,q,j,by rw [f,g];rfl⟩

theorem copies (p t) (h : order p t=true) :
    p.sellerCopy=⟨p.contract.seller,text p⟩ ∧ p.buyerCopy=⟨p.contract.buyer,text p⟩ ∧
    Origin.Agreed p.signatures := by
  have g := ((joined _ _ h).2.2.2.1).1
  have a : attached p=true := ((Bool.and_eq_true _ _).mp h).2
  simp only [attached,Bool.and_eq_true,beq_iff_eq] at a
  exact ⟨a.1,a.2,g⟩

theorem fixedPrice (p q t u) (a : order p t=true) (b : order q u=true)
    (h : p.sellerCopy=q.sellerCopy ∨ p.buyerCopy=q.buyerCopy) :
    p.contract=q.contract ∧ p.first=q.first ∧ p.part=q.part ∧ p.last=q.last ∧
    p.price=q.price ∧ p.goods=q.goods := by
  obtain ⟨v,w,_⟩ := copies _ _ a
  obtain ⟨m,n,_⟩ := copies _ _ b
  have same : text p=text q := by
    rcases h with h|h
    · rw [v,m] at h;exact (Signed.mk.inj h).2
    rw [w,n] at h;exact (Signed.mk.inj h).2
  obtain ⟨_,s,d,e,f⟩ := Page.mk.inj same
  obtain ⟨i,j,_⟩ := joined _ _ a
  obtain ⟨k,l,_⟩ := joined _ _ b
  exact ⟨s,d,e,f,by rw [i,k,s],by rw [j,l,s]⟩

def onTime (p : Plan) :=
  decide (p.part≤volume p.price p.first p.paid ∧ p.price.units≤volume p.price p.last p.paid)

def sent (u : Moment) := Moment.mk u.day (u.pos+1)
def file (p : Plan) : Personal.File :=
  ⟨p.price,p.contract.concluded,
    if volume p.price p.first p.paid<p.part then some (sent p.first)
    else if volume p.price p.last p.paid<p.price.units then some (sent p.last) else none⟩

def answer (p : Plan) (c : Cover) (t : Moment) :=
  if order p t then (evaluate c (file p) p.currency t p.paid).map (fun z => (onTime p,z))
  else none

theorem result (p c t b z) : answer p c t=some (b,z) ↔
    order p t=true ∧ evaluate c (file p) p.currency t p.paid=some z ∧
    onTime p=b := by
  cases k : order p t <;> simp [answer,k,Option.map_eq_some']

theorem fulfilled (p c t z) (h : answer p c t=some (true,z)) :
    Qualifies p.goods p.delivered ∧ p.goods.units=p.delivered.what.units ∧
    (file p).defaultAt=none ∧ z.account.openAmount=0 ∧ z.request=none := by
  obtain ⟨m,v,w⟩ := (result ..).mp h
  simp only [order,Bool.and_eq_true,beq_iff_eq,and_assoc,direct_iff] at m
  obtain ⟨_,_,_,_,_,_,_,_,q,g,_,_,_,u,_⟩ := m
  unfold onTime at w
  have x := of_decide_eq_true w
  have n : p.last.through t=true := by
    simp only [Moment.through_iff,Moment.before_iff] at u ⊢;omega
  have j := Nat.le_trans x.2 (cut_monotone p.price p.paid p.last t n)
  have k := noDemand _ _ _ _ _ _ _ v ((received_iff ..).mp rfl) j
  exact ⟨q,g.symm,by simp [file,Nat.not_lt_of_le x.1,Nat.not_lt_of_le x.2],k.1,k.2.2⟩

theorem remaining (p c t b z) (h : answer p c t=some (b,z)) (r : Suit) (s : z.request=some r) :
    b=false ∧ ∃ n, Received p.price t p.paid n ∧ n<p.price.units ∧ r.qty≤p.price.units-n := by
  have w : b=false := by
    cases b
    · rfl
    rw [(fulfilled _ _ _ _ h).2.2.2.2] at s
    contradiction
  obtain ⟨_,v,_⟩ := (result ..).mp h
  obtain ⟨n,m,_,k,_,rfl⟩ := (stillDue _ _ _ _ _ _ _ v).mp s
  exact ⟨w,n,m,k,Nat.min_le_left ..⟩
end Dogma.Backing.Schedule
