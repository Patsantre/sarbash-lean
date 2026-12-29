import Dogma.RateTrials


set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Overdue.Custody
open Deposit
inductive Stop where | legal | actual deriving Repr, DecidableEq
inductive Status where | final (day : Nat) | awaiting | reopened deriving Repr, DecidableEq

def cutoff (f : File) (u : Contribution) (xs : Tape) (t : Moment) (v : Stop) := do
  let p ← check f u xs t
  if !Foreign.money f.debt.object then none else
    match p,v with
    | .out .buyer,_ => some Status.reopened
    | _,.legal => some (.final u.receipt.time.day)
    | .held,.actual => some .awaiting
    | .out .seller,.actual =>
      (payments (part xs t)).head?.map fun (e : Step) => .final e.time.day

theorem entry (f u xs t d) : cutoff f u xs t .legal=some (.final d) ↔
    (∃ k, f.debt.object=.money k) ∧
    (Accounted f u xs t .held ∨ Accounted f u xs t (.out .seller)) ∧
    u.receipt.time.day=d := by
  simp only [← check_iff,← Foreign.money_iff]
  cases h : check f u xs t with
  | none => simp [cutoff,h]
  | some p =>
    cases p with
    | held => cases e : Foreign.money f.debt.object <;> simp [cutoff,h,e]
    | out x => cases x <;> cases e : Foreign.money f.debt.object <;> simp [cutoff,h,e]

theorem receipt (f u xs t d) : cutoff f u xs t .actual=some (.final d) ↔
    (∃ k, f.debt.object=.money k) ∧ Accounted f u xs t (.out .seller) ∧
    ∃ e, payments (part xs t)=[e] ∧ e.time.day=d := by
  simp only [← check_iff,← Foreign.money_iff]
  cases h : check f u xs t with
  | none => simp [cutoff,h]
  | some p =>
    cases p with
    | held => cases b : Foreign.money f.debt.object <;> simp [cutoff,h,b]
    | out x =>
      cases x with
      | buyer => cases b : Foreign.money f.debt.object <;> simp [cutoff,h,b]
      | seller =>
        obtain ⟨e,k,_,_⟩ := ((check_iff ..).mp h).2.2
        cases b : Foreign.money f.debt.object <;> simp [cutoff,h,k,b]

def count (first : Nat) : Status → Option Nat
  | .final d => some (d+1-first)
  | _ => none

open Deposit.Trials
def fund := promised proceeds .simple
def paid : Tape := [advise fund,act fund 5 7 1 .arrives,
    act fund 7 7 2 (.paid .seller fund.debt.object fund.debt.units)]
def result (xs day v) := cutoff fund (tender fund) xs (endDay day) v
def amount (xs day v) := do
  let n ← (result xs day v).bind (count 4)
  price (Trials.every fund.debt.units) (Trials.every 36500) 4 n 365 (fun _ => 365)
theorem histories :
    result paid 6 .legal=some (.final 5) ∧ result paid 6 .actual=some .awaiting ∧
    amount paid 7 .legal=some 2 ∧ amount paid 7 .actual=some 4 ∧
    result (splitPath fund .buyer) 7 .legal=some (.final 5) ∧
    result (splitPath fund .buyer) 8 .legal=some .reopened ∧
    result (splitPath fund .buyer) 8 .actual=some .reopened ∧
    amount (splitPath fund .buyer) 8 .legal=none ∧
    result [act fund 7 7 2 (.paid .seller fund.debt.object fund.debt.units)] 7 .actual=none := by
  decide
end Dogma.Overdue.Custody

namespace Dogma.Overdue.Refund
open Reserve
def returnDebt (p : Pact) (n : Nat) (currency : Key) : Bond :=
  ⟨19,p.deal,p.event,.agreement,p.holder,p.giver,.doAct,.money currency,n⟩

def amount (r : Rationale) (a : Redirect) (w p x : Bool) := do
  let s ← Tests.result a
  let .money c := Tests.repair.pact.asset | none
  let b := returnDebt Tests.repair.pact s.back c
  if late r b.units w p x then
    let file : Book := ⟨⟨b,.evasion,some 10,.yes,0,0,0⟩,[],11,none⟩
    price (capital .quotation file Trials.responsible) (Trials.every 91250) 10 2 365 (fun _ => 365)
  else some 0

theorem distinct :
    useFee .negotiated .silent 1 7 6 11=some 0 ∧
    amount .negotiated .none true false false=some 2 ∧
    amount .negotiated .none false false false=some 0 ∧
    amount .negotiated .none true true false=some 0 ∧
    amount .negotiated .none true true true=some 2 ∧
    amount .broadExclusion .none true false false=some 0 ∧
    amount .negotiated .unknown true false false=none ∧
    amount .negotiated (Tests.second ⟨5,1⟩) true false false=some 0 := by decide
end Dogma.Overdue.Refund
