import Dogma.PaidAsNew
import Dogma.AssumptionDefence
import EqDInside



set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

namespace Dogma.Assumption.Takeover.PaidAsNew
open Obligations.DebtAssumption
open Internal (face amount)
open Compare.D (terms outRow startN booked oldFigures acc taken)

def cut : Defence.Time := Cession.Archive.clock Internal.paid
def seen : Defence.Time := ⟨4,0⟩




def book (x : Internal.Record) : Defence.File :=
  { agreement := pact x.text
    facts := {completeThrough := ⟨10,0⟩, assents := signatures x.text x.signed}
    debt := {Compare.D.source (terms (face x)) (Cession.Archive.clock Internal.born) ⟨10,0⟩
             with contract := x.text.ref.contract}
    journal := (Compare.D.external .principal x.transfer).toList }

def route (c : Clause) : Obligations.DebtAssumption.Mode :=
  if c = .subsidiary then .subsidiary else .solidary



def Posted (x : Internal.Record) : Prop :=
  ∃ s d, (book x).atTime cut seen = .ok (s,d) ∧ d.mode = route x.text.clause

theorem row (x) (h : Payment x) :
    (book x).journal = [outRow (amount x)] ∧
    (book x).rows cut = .ok [outRow (amount x)] := by
  have j : (book x).journal = [outRow (amount x)] := by
    change (Compare.D.external .principal x.transfer).toList = _
    rw [h.event]
    rfl
  refine ⟨j,?_⟩
  unfold File.rows
  rw [j]
  rfl

def state (x : Internal.Record) : Running Key Person (face x) :=
  {booked (face x) (amount x) with
    incomingPayments := [⟨cut,amount x,route x.text.clause⟩]}

theorem posting (x) (h : Payment x) (d : Obligations.DebtAssumption.Decision)
    (m : d.mode = route x.text.clause) :
    (book x).debt.post (book x).agreement.ref (book x).carriedCapacity
      (startN (face x)) d 3 cut ⟨3,1,1,amount x,.principal⟩ = .ok (state x) := by
  have cr : (startN (face x)).account.creditable 1 (amount x) = amount x := by
    simp [startN,Obligations.PluralObligation.Account.start,
      Obligations.PluralObligation.Account.creditable,
      Obligations.PluralObligation.Account.claimAmount,
      Obligations.PluralObligation.Account.remaining,
      Obligations.PluralObligation.Account.received,Nat.min_eq_left h.cap]
  have pays : d.mode.owesIncoming = true := by rw [m]; unfold route; split <;> rfl
  have ref : (book x).agreement.ref = x.text.ref := rfl
  have item : (book x).debt.claim.item = 1 := rfl
  unfold Source.post
  simp only [ref,h.holder,h.incoming,h.original,item,pays,cr,beq_self_eq_true,if_true]
  simp [pure,Except.pure,bind,Except.bind,cr,h.positive,Nat.ne_of_gt h.positive,
    state,booked,m]
  repeat' first | apply And.intro | rfl

theorem recorded (x) (h : Payment x) (post : Posted x) :
    ∃ d, (book x).atTime cut seen = .ok (state x,d) ∧ d.mode = route x.text.clause := by
  obtain ⟨s,d,ok,m⟩ := post
  have tail {α β : Type} (v : Except Problem α) (w : Except Problem β) (y : β)
      (p : (v >>= fun _ => w) = .ok y) : w = .ok y := by
    cases v <;> cases p <;> rfl
  have run := ok
  unfold File.atTime at run
  replace run := tail _ _ _ run
  have ref : (book x).agreement.ref = x.text.ref := rfl
  have con : (book x).debt.contract = x.text.ref.contract := rfl
  have key : (book x).debt.claim.id = 7 := rfl
  have creditor : (book x).debt.claim.creditor = 1 := rfl
  have debtor : (book x).debt.claim.debtor = 2 := rfl
  unfold Source.run at run
  simp only [ref,con,h.key,h.holder,h.original,creditor,debtor,key,
    bne_self_eq_false,Bool.false_or,Bool.false_eq_true,↓reduceIte,(row x h).1] at run
  let entry (v : Obligations.DebtAssumption.Decision) :=
    (book x).debt.post (book x).agreement.ref (book x).carriedCapacity
      (startN (face x)) v 3 cut ⟨3,1,1,amount x,.principal⟩
  have r0 : cut.before (book x).debt.time = false := rfl
  have r1 : (book x).debt.through.before cut = false := rfl
  have rows : (Obligations.ClaimTransfer.rowsThrough 7 (book x).debt.time cut
      ((book x).debt.carried ++ [outRow (amount x)]) (book x).debt.includeOpening).mapError
      Problem.ledger = .ok [outRow (amount x)] := rfl
  simp only [r0,r1,Bool.false_eq_true,↓reduceIte,rows,bind,Except.bind,pure,Except.pure,
    forIn,List.forIn,List.forIn.loop] at run
  have time : Compare.D.stamp (Compare.D.outlay (amount x)) = cut := rfl
  cases z : (book x).agreement.decide (book x).facts cut seen with
  | error e => simp [z] at run
  | ok c =>
    simp only [outRow,time,z] at run
    cases y : entry c with
    | error e =>
      simp only [entry] at y
      simp only [←ref] at run
      simp only [startN] at y
      simp [y] at run
    | ok r =>
      have e := y
      simp only [entry,startN] at e
      simp only [←ref] at run
      simp [e] at run
      obtain ⟨rfl,rfl⟩ := run
      have q : entry c = .ok (state x) := posting x h c m
      rw [q] at y
      cases y
      exact ⟨c,ok,m⟩

theorem external (x) (h : Payment x) (post : Posted x) :
    ∃ s d, (book x).atTime cut seen = .ok (s,d) ∧ d.mode = route x.text.clause ∧
      s.incomingPayments = [⟨cut,amount x,d.mode⟩] ∧ s.excess = 0 ∧
      s.account.attributed 1 = amount x ∧ s.account.attributed 0 = 0 ∧
      s.account.remaining + amount x = face x := by
  obtain ⟨d,g,m⟩ := recorded x h post
  obtain ⟨r,n,o,e⟩ := oldFigures _ _ h.cap
  exact ⟨_,d,g,m,by rw [m]; rfl,e,n,o,congrArg (· + amount x) r |>.trans
    (Nat.sub_add_cancel h.cap)⟩



theorem gross (x) (h : Payment x) (post : Posted x) :
    (book x).inside cut seen (fun _ => id) = .ok (taken (amount x) 0) := by
  obtain ⟨d,g,_⟩ := recorded x h post
  have due : (book x).internalAt cut seen = .ok (acc (amount x) 0) := by
    unfold File.internalAt
    rw [g]
    simp only [(row x h).2,state,route]
    split <;> change Except.ok (acc (0 + amount x) 0) = _ <;> simp
  unfold File.inside
  rw [due]
  have incoming : (book x).agreement.ref.incoming = 3 := h.incoming
  simp [acc,InternalBalance.remaining,InternalBalance.compensation,taken,incoming,
    Obligations.ClaimTransfer.Claim.duty,Compare.D.duty,pure,Except.pure,bind,Except.bind,
    Nat.ne_of_gt h.positive]
  repeat' first | apply And.intro | rfl

end Dogma.Assumption.Takeover.PaidAsNew
