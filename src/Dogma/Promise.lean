import Dogma.PersonalSource
set_option autoImplicit false
namespace Dogma.Personal.Promise
open Obligations.Surety (Terms Formation Receipt Debt Component)
inductive Kind where | ordinary | inKind
  deriving Repr, DecidableEq
structure Suit where
  k : Person
  p : Person
  instrument : Key
  principal : Key
  asset : Object
  qty : Nat
  deriving Repr, DecidableEq
structure Frame where
  i : Instrument
  b : Bond
  matured : Bool
  unpaid : Option Nat
  currency : Nat
  paidUnder : Nat
def amount (f : Frame) (n : Nat) :=
  min n ((f.i.totalPaymentLimit.map (·-f.paidUnder)).getD n)
def eligible (f : Frame) :=
  match f.i.check with
  | .ok _ => f.matured && f.i.selects f.b.key f.b.debtor f.b.creditor
  | _ => false

def suit (f : Frame) (asset : Object) (q : Nat) : Suit :=
  ⟨f.i.creditor,f.i.surety,f.i.id,f.b.key,asset,q⟩
def demand (kind : Kind) (f : Frame) : Option Suit :=
  if !eligible f then none else
  match kind with
  | .ordinary => f.unpaid.bind fun n =>
      if amount f n=0 then none else some (suit f (.money f.currency) (amount f n))
  | .inKind => if f.i.totalPaymentLimit.isNone && f.b.units>0 then
      some (suit f f.b.object f.b.units) else none

theorem threshold (f : Frame) : eligible f=true ↔ Founded f.i ∧ f.matured=true ∧
    f.b.debtor=f.i.debtor ∧ f.b.creditor=f.i.creditor ∧
    (f.i.scope=.specified f.b.key ∨ f.i.scope=.allExistingAndFuture) := by
  rw [← founded,←selected]
  unfold eligible
  cases f.i.check with
  | ok u => cases u;simp
  | error => simp

theorem action (f : Frame) (r : Suit) :
    demand .ordinary f=some r ↔ eligible f=true ∧ ∃ n, f.unpaid=some n ∧
    0<amount f n ∧ r=suit f (.money f.currency) (amount f n) := by
  cases ok : eligible f <;> cases k : f.unpaid <;> simp [demand,k,ok]
  rename_i n
  by_cases h : amount f n=0
  · simp [h]
  simp [h,Nat.pos_of_ne_zero h,eq_comm]
theorem oneWay (f : Frame) (r : Suit) (h : demand .ordinary f=some r) :
    r.k=f.i.creditor ∧ r.p=f.i.surety ∧ r.k≠r.p ∧ r.instrument=f.i.id ∧
    r.asset=.money f.currency ∧ 0<r.qty ∧ ∀ cap, f.i.totalPaymentLimit=some cap →
      r.qty ≤ cap-f.paidUnder := by
  obtain ⟨active,n,_,pos,rfl⟩ := (action f r).mp h
  refine ⟨rfl,rfl,((threshold f).mp active).1.2.1,rfl,rfl,pos,?_⟩
  intro c e; simp [suit,amount,e]; omega
theorem experiment (f : Frame) (r : Suit) :
    demand .inKind f=some r ↔ eligible f=true ∧ f.i.totalPaymentLimit=none ∧
      0<f.b.units ∧ r=suit f f.b.object f.b.units := by
  cases h : eligible f <;> cases k : f.i.totalPaymentLimit <;> simp [demand,h,k]
  by_cases m : 0<f.b.units <;> simp [m,eq_comm]

structure Result where
  creditor : Nat
  successor : Nat
  freeLimit : Nat
  deriving Repr, DecidableEq
def post (owed cap paid : Nat) : Option Result :=
  if paid≤min owed cap then some ⟨owed-paid,paid,cap-paid⟩ else none
theorem post_iff (owed cap paid : Nat) (r : Result) :
    post owed cap paid=some r ↔
      r.creditor+r.successor=owed ∧ r.successor=paid ∧ r.successor+r.freeLimit=cap := by
  obtain ⟨x,y,z⟩ := r
  simp [post];omega

def work : Frame := ⟨{bank with scope:=.specified 7,totalPaymentLimit:=some 40},
  {old.debt with object:=.work 9,units:=1},true,some 40,1,0⟩
def direct : Frame := {work with i:={work.i with totalPaymentLimit:=none}}
theorem trial :
    demand .ordinary work=some ⟨1,2,100,7,.money 1,40⟩ ∧
    demand .ordinary {work with unpaid:=none}=none ∧
    demand .ordinary {work with matured:=false}=none ∧
    demand .ordinary {work with b:={work.b with debtor:=3}}=none ∧
    demand .inKind direct=some ⟨1,2,100,7,.work 9,1⟩ ∧
    (demand .ordinary direct).map Suit.asset=some (.money 1) ∧
    post 100 40 20=some ⟨80,20,20⟩ ∧ post 100 40 41=none ∧
    post 100 40 0=some ⟨100,0,40⟩ ∧ post 100 40 40=some ⟨60,40,0⟩ := by decide

def actual (t : Instrument) (ds : List Exposure) (j : List (Receipt Nat)) :=
  (t.amount 20 ds j).toOption
def invoice : Exposure := ⟨7,0,1,0,{compensation:={penalty:=0,damages:=40}},{}⟩
def x : Exposure := ⟨7,0,1,70,{},{}⟩
def y : Exposure := ⟨8,0,1,80,{},{}⟩
theorem readings :
    actual bank [x,y] []=some 100 ∧ actual bank [y,x] []=some 100 ∧
    actual bank [x,x] []=none ∧
    actual bank [x,{y with overduePrincipal:=60}] [⟨8,10,.principal,20,some 100⟩]=some 80 ∧
    actual {bank with totalPaymentLimit:=some 0} [x,y] []=some 0 ∧
    actual {bank with totalPaymentLimit:=none} [x,y] []=none ∧
    actual work.i [invoice] []=some 40 ∧
    actual work.i [invoice] [⟨7,10,.damages,20,some 100⟩]=some 20 ∧
    actual work.i [{invoice with charges:={damagesEstablished:=false}}] []=none := by decide
end Dogma.Personal.Promise
