import Dogma.CessionPosting
import Dogma.CostClaim



set_option autoImplicit false
namespace Dogma.Cession.Bank.Price
structure Banks where
  move : Move
  unit : Key
  client : Person
  debtorBank : Key
  was : Key
  now : Key
  former : Key
  current : Key
  deriving DecidableEq

structure Rate where
  bank : Key
  currency : Key
  localFee : Nat
  otherFee : Nat
  start : Moment
  last : Moment
  deriving DecidableEq

def amount (a : Rate) (dest : Key) :=
  if a.bank=dest then a.localFee else a.otherFee
def whereTo (b : Banks) (k : Key) :=
  if k=b.former then some b.was else if k=b.current then some b.now else none

def appliesTo (x : Placement) (b : Banks) (a : Rate) (t : Moment) :=
  b.move==x.m && b.unit==x.unit && b.client==x.m.debtor && b.former==x.former &&
    b.current==x.current && a.bank==b.debtorBank && a.currency==x.unit &&
    t.inside a.start a.last

def Applies (x : Placement) (b : Banks) (a : Rate) (t : Moment) :=
  b.move=x.m ∧ b.unit=x.unit ∧ b.client=x.m.debtor ∧ b.former=x.former ∧ b.current=x.current ∧
  a.bank=b.debtorBank ∧ a.currency=x.unit ∧ a.start.through t=true ∧ t.through a.last=true

theorem scope (x b a t) : appliesTo x b a t=true ↔ Applies x b a t := by
  simp [appliesTo,Applies,Moment.inside,and_assoc]

def priced (x : Placement) (b : Banks) (a : Rate) (p : Posting) (c : Charge) :=
  appliesTo x b a p.booked && matchesFee x p c &&
    (whereTo b p.number).any (fun n => amount a n==c.charged) && amount a b.was==c.usual

theorem price (x b a p c) : priced x b a p c=true ↔
    Applies x b a p.booked ∧ c.posting=p.id ∧ c.move=x.m ∧ c.customer=x.m.debtor ∧
    c.unit=x.unit ∧ (∃ n, whereTo b p.number=some n ∧ amount a n=c.charged) ∧
    amount a b.was=c.usual := by
  cases h : whereTo b p.number <;> simp [priced,scope,matchesFee,Option.any,h,and_assoc]

theorem localDest {x b a p c} (h : priced x b a p c=true) (k : p.number=b.former) :
    c.charged=c.usual := by
  obtain ⟨_,_,_,_,_,⟨n,j,u⟩,v⟩ := (price ..).mp h
  simp [whereTo,k] at j
  rw [←u,←v,j]

theorem switched {x b a p c} (h : priced x b a p c=true) (k : p.number=b.current)
    (different : b.current≠b.former) :
    c.charged-c.usual=amount a b.now-amount a b.was := by
  obtain ⟨_,_,_,_,_,⟨n,j,u⟩,v⟩ := (price ..).mp h
  simp [whereTo,k,different] at j
  rw [←u,←v,j]

def itemized (x : Placement) (b : Banks) (a : Rate) (i : Instruction) (p : Posting)
    (c : Charge) (t : Moment) (v : Cost.Reading) (box : Mail.Box) :=
  if priced x b a p c then examine x i p t c v box else none

theorem statement (x b a i p c t v box y) :
    itemized x b a i p c t v box=some y ↔
      priced x b a p c=true ∧ ∃ s e, place x t=some s ∧ credit x i p t=some e ∧
      y=report x i p t c v box s e := by
  cases g : priced x b a p c <;> simp [itemized,g,examine_iff]

theorem fixed {x b a i p c t v box y} (h : itemized x b a i p c t v box=some y)
    (j : Instruction) (same : {i with number:=j.number}=j) :
    ∃ r, itemized x b a j p c t v box=some r ∧ r.postedTo=y.postedTo ∧
      r.statement=y.statement ∧ r.expense=y.expense ∧ r.intended=owner x j.number := by
  obtain ⟨q,s,e,g,u,rfl⟩ := (statement ..).mp h
  have eq : credit x j p t=some e := by
    rw [← same]
    exact u
  exact ⟨_,(statement ..).mpr ⟨q,s,e,g,eq,rfl⟩,rfl,rfl,rfl,rfl⟩
end Dogma.Cession.Bank.Price
