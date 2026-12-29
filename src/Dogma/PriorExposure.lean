import Dogma.PriorAccount
set_option autoImplicit false
namespace Dogma.Venue.Bank.Prior

structure Freeze where
  bank : Key
  payment : Item Posting
  risk : Key
  deriving Repr, DecidableEq
structure Balance where
  payment : Item Posting
  currency : Key
  atDate : Moment
  refunded : Nat
  deriving Repr, DecidableEq

def evidence (t : Moment) (e : Extra) (s : Switch) (x : Attempt) (d : Item Freeze) (k : Balance) :=
  e.addedRisk && e.danger==some x.issue && d.what.risk==x.issue &&
  d.deal==x.transfer.deal && d.uid != s.opened.uid && d.uid != s.closed.uid &&
  d.uid != x.transfer.uid && x.message.all (fun l => l.uid != d.uid) &&
  d.what.bank==x.account.institution && d.what.payment==x.transfer &&
  x.transfer.time.earlier d.time && d.time.through t &&
  k.payment==x.transfer && k.currency==x.currency && k.atDate==t &&
  decide (k.refunded<x.transfer.what.amount)

def Evidence (t : Moment) (e : Extra) (s : Switch) (x : Attempt) (d : Item Freeze) (k : Balance) :=
  e.addedRisk=true ∧ e.danger=some x.issue ∧ d.what.risk=x.issue ∧
  d.deal=x.transfer.deal ∧ d.uid≠s.opened.uid ∧ d.uid≠s.closed.uid ∧
  d.uid≠x.transfer.uid ∧ (∀ l,x.message=some l → l.uid≠d.uid) ∧
  d.what.bank=x.account.institution ∧ d.what.payment=x.transfer ∧
  x.transfer.time.earlier d.time=true ∧ d.time.through t=true ∧
  k.payment=x.transfer ∧ k.currency=x.currency ∧ k.atDate=t ∧
  k.refunded<x.transfer.what.amount

theorem evidence_iff (t e s x d k) : evidence t e s x d k=true ↔ Evidence t e s x d k := by
  cases h : x.message <;> simp [evidence,Evidence,h,Option.all,and_assoc]

def endangered (m : Move) (t : Moment) (e : Extra) (s : Switch) (x : Attempt)
    (d : Item Freeze) (k : Balance) :=
  if eligible m t e s x && evidence t e s x d k then
    some (m.movedBy,x.transfer.what.amount-k.refunded)
  else none

theorem endangered_iff (m t e s x d k p n) : endangered m t e s x d k=some (p,n) ↔
    Route m t e s x ∧ Evidence t e s x d k ∧ p=m.before.claim.creditor ∧
    n>0 ∧ k.refunded+n=x.transfer.what.amount := by
  unfold endangered
  split
  · next h =>
    rw [Bool.and_eq_true,admissible,evidence_iff] at h
    have z := (atRisk _ _ _ _ _ h.1.2).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,lt⟩ := h.2
    simp only [h.1,h.2,true_and,Option.some.injEq,Prod.mk.injEq,z]
    exact ⟨fun ⟨a,_b⟩ => ⟨a.symm,by omega,by omega⟩,
           fun ⟨a,_,_b⟩ => ⟨a.symm,by omega⟩⟩
  · next h =>
    rw [Bool.and_eq_true,admissible,evidence_iff] at h
    exact ⟨(fun q => by cases q),fun ⟨a,b,_⟩ => False.elim (h ⟨a,b⟩)⟩

theorem noReturn (m t e s x d k p n) (ok : endangered m t e s x d k=some (p,n))
    (noneBack : k.refunded=0) :
    documented m t e (toOld x true true) s=true ∧ n=x.transfer.what.amount := by
  obtain ⟨⟨_,a⟩,⟨u,v,_⟩,_,_,b⟩ := (endangered_iff ..).mp ok
  exact ⟨(allocated ..).mpr ⟨a,u,v,rfl,rfl⟩,by simpa [noneBack] using b⟩

theorem whoPays (m t e s x d k p n a b q)
    (r : endangered m t e s x d k=some (p,n)) (u : outlay m t e s x=some (a,b,q)) :
    p=a ∧ p=m.before.claim.creditor ∧ b=m.before.claim.debtor ∧ b≠a ∧
    n≤m.before.claim.units ∧ q+e.baseCost=e.totalCost := by
  obtain ⟨⟨⟨_,_,_,_,_,limit⟩,h⟩,_,c,_,paid⟩ := (endangered_iff ..).mp r
  obtain ⟨_,_,_,costSum,r1,r2⟩ := (outlay_iff ..).mp u
  obtain ⟨i,j,_⟩ := atRisk _ _ _ _ _ h
  have ne := h.2.2.2.2.1
  exact ⟨c.trans (i.symm.trans r1),c,r2.symm.trans j,by rw [← r1,← r2];exact Ne.symm ne,
    by omega,by omega⟩
end Dogma.Venue.Bank.Prior
