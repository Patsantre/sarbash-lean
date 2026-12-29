import Dogma.ReserveTrials
set_option autoImplicit false
namespace Dogma.Reserve



def dated (r v) (x : File) (t) (u : Option Moment) (c : Redirect) :=
  if u.all (fun d => x.born.through d) then settle r v x t u c else none

theorem dated_iff (r v x t u c a) : dated r v x t u c=some a ↔
    (∀ d, u=some d → x.born.through d=true) ∧ settle r v x t u c=some a := by
  cases u with
  | none => simp [dated,Option.all]
  | some d => cases h : x.born.through d <;> simp [dated,Option.all,h]

namespace RepairLink
open Backing

structure Clause where
  value : Key
  event : Key
  deadline : Moment
  fund : Wire
  deriving DecidableEq

def image (a : Carry.File) (x : Carry.Loss) (c : Clause) : File :=
  let s := a.main.main
  ⟨⟨Carry.continueWith a,s.deal,a.main.provider,s.creditor,.money c.value,
      a.next.key,c.event,c.deadline⟩,
    c.fund,⟨x.work,x.against,x.dueTo,.money c.value,x.amount,.loss⟩,
    x.onDate,x.caused,⟨x.deal,c.event,x.onDate⟩,none⟩

def coherent (a : Carry.File) (x : Carry.Loss) (c : Clause) (t : Moment) :=
  let z := image a x c
  given z.pact c.fund t && c.fund.sent == a.reserved &&
    c.fund.time.through a.date && a.main.main.object == Object.money c.value &&
    a.next.deal == a.main.main.deal && x.onDate.through c.deadline

def Coherent (a : Carry.File) (x : Carry.Loss) (c : Clause) (t : Moment) :=
  Carry.continueWith a=true ∧ a.main.provider≠a.main.main.creditor ∧
  c.fund.deal=a.main.main.deal ∧ c.fund.payer=a.main.provider ∧
  c.fund.payee=a.main.main.creditor ∧ c.fund.asset=.money c.value ∧
  c.fund.time.through t=true ∧ c.fund.time.through c.deadline=true ∧
  0<c.fund.sent ∧ c.fund.sent=a.reserved ∧ c.fund.time.through a.date=true ∧
  a.main.main.object=.money c.value ∧ a.next.deal=a.main.main.deal ∧
  x.onDate.through c.deadline=true

theorem coherent_iff (a x c t) : coherent a x c t=true ↔ Coherent a x c t := by
  simp [coherent,Coherent,given_iff,image,admitted,and_assoc]

def compare (a : Carry.File) (x : Carry.Loss) (c : Clause) (t : Moment) := do
  let r ← Carry.accounts a x t true
  if coherent a x c t then
    let b ← dated .automatic .independent (image a x c) t (some t) .none
    return (r,b)
  else none

theorem outcome (a x c t r) (made : Carry.accounts a x t true=some r)
    (h : coherent a x c t=true) :
    dated .automatic .independent (image a x c) t (some t) .none=
      some ⟨min a.reserved x.amount,0,0,a.reserved-min a.reserved x.amount,true⟩ := by
  obtain ⟨rep,work,deal,party,_,happened,past,_,_⟩ := (Carry.accounts_iff ..).mp made
  obtain ⟨_,_,_,_,_,sameK,_⟩ := rep
  have fromD := Carry.sameProvider _ _ _ _ _ made
  have toK : x.dueTo=a.main.main.creditor := party.trans sameK.symm
  have start : c.fund.time.through a.date=true := ((coherent_iff ..).mp h).2.2.2.2.2.2.2.2.2.2.1
  have first : c.fund.time.through x.onDate=true := by
    simp only [Moment.through_iff] at start happened ⊢
    omega
  simp only [coherent,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨fund,sum⟩,_⟩,_⟩,sameDeal⟩,deadline⟩ := h
  have z : matchClaim (image a x c).pact (image a x c).due=true := by
    simp [matchClaim,image,work,←fromD,toK,eligible]
  have parties : related (image a x c)=true := by
    simp [related,image,work,←fromD,toK]
  have counted : covered .automatic .independent (image a x c) t=true := by
    have e : occurs (image a x c).pact c.fund (image a x c).trigger t=true := by
      simp [occurs,image,deal,sameDeal,Moment.inside,first,deadline,past]
    have same : (image a x c).born.through (image a x c).trigger.atTime=true := by
      simp [image,Moment.through]
    simp only [covered,show (image a x c).funding=c.fund by rfl,fund,z,e,same]
    rfl
  have closed : beforeEnd t (some t)=t := by simp [beforeEnd]
  have done (k) : close (image a x c) t (some t) k=true := by
    exact (close_iff ..).mpr (.inl ⟨t,rfl,by simp [Moment.through]⟩)
  rw [dated_iff]
  refine ⟨?_,?_⟩
  · rintro u h
    cases h
    exact past
  simp only [settle,closed,applicable,parties,z,draw,counted,if_true,done,
    show (image a x c).funding=c.fund by rfl,fund,sum,
    show (image a x c).due.amount=x.amount by rfl]
  rfl

theorem allSizes (a x c t r b) : compare a x c t=some (r,b) ↔
    Carry.accounts a x t true=some r ∧ Coherent a x c t ∧
    b=⟨min a.reserved x.amount,0,0,a.reserved-min a.reserved x.amount,true⟩ := by
  rw [←coherent_iff]
  cases h : Carry.accounts a x t true with
  | none => simp [compare,h]
  | some z =>
    cases u : coherent a x c t
    · simp [compare,h,u]
    · simp [compare,h,u,outcome _ _ _ _ _ h u,eq_comm]

theorem sameAmounts (a x c t r b) (ok : compare a x c t=some (r,b)) :
    r.rentClaim=none ∧ r.creditedToLoss=b.used ∧ r.refundable=b.back ∧
    b.used+b.back=c.fund.sent ∧ b.held=0 := by
  obtain ⟨paid,valid,rfl⟩ := (allSizes ..).mp ok
  obtain ⟨old,bal,val,empty,_⟩ := Carry.used _ _ _ _ _ paid
  have limit := empty rfl
  rw [if_pos valid.1] at val
  have fund := valid.2.2.2.2.2.2.2.2.2.1
  refine ⟨old,val,?_,?_,rfl⟩ <;> dsimp only <;> omega

open Backing.Carry.Tests
def clause : Clause := ⟨1,5,⟨7,0⟩,⟨17,10,20,.money 1,⟨1,0⟩,100⟩⟩
def check (n : Nat) (a := lease) (c := clause) :=
  (compare a {damages with amount:=n} c ⟨6,1⟩).map (fun z =>
    (z.1.creditedToLoss,z.1.refundable,z.2.used,z.2.back))

theorem changes :
    check 0=some (0,100,0,100) ∧ check 60=some (60,40,60,40) ∧
    check 100=some (100,0,100,0) ∧ check 101=some (100,0,100,0) ∧
    check 60 special=none ∧ check 60 lease {clause with fund:={clause.fund with payer:=11}}=none ∧
    check 60 lease {clause with fund:={clause.fund with time:=⟨3,2⟩}}=none ∧
    check 60 lease {clause with deadline:=⟨5,1⟩}=none ∧
    check 60 lease {clause with deadline:=⟨5,2⟩}=some (60,40,60,40) ∧
    dated .automatic .independent Tests.repair ⟨6,1⟩ (some ⟨5,1⟩) .none=none ∧
    dated .automatic .independent Tests.repair ⟨6,1⟩ (some ⟨5,2⟩) .none=
      some ⟨60,0,0,40,true⟩ := by
  repeat' first | apply And.intro | rfl
end RepairLink
end Dogma.Reserve
