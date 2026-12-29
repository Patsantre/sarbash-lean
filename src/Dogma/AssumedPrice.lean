import Dogma.AssumedRoll
import Dogma.AssumedScope
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
namespace Dogma.Assumption.Defence.Price
open Obligations.DebtAssumption

abbrev Bill := PriceEvidence Key Person Nat Nat
abbrev Demand := Option (Obligations.Obligation Person Nat)

structure Raw where
  beforeDeliveryReview : Demand
  hearing : Option (Claims Person Nat)



def money (p : Bill) := {p with exchange:={p.exchange with pay:=id}}

def raw (f : File) (r : Rights Key Person) (p : Option Bill) (c s : Time) (plead : Bool) :
    Except Problem Raw := do
  let before ← Roll.useCase f c (f.incomingPrincipal r none c s (fun _ => id))
  let some x := p | return ⟨before,none⟩
  let full ← f.priceClaims (money x) c s plead
  return ⟨before,some full⟩

theorem separated (f r p c s plead z) :
    raw f r p c s plead = .ok z ↔
    Roll.AtDate f c ∧ f.incomingPrincipal r none c s (fun _ => id) = .ok z.beforeDeliveryReview ∧
     ((p = none ∧ z.hearing = none) ∨
      ∃ x a, p = some x ∧ f.priceClaims (money x) c s plead = .ok a ∧ z.hearing = some a) := by
  cases g : Roll.clear f c with
  | false => simp [raw,Roll.useCase,g,← Roll.names,bind,Except.bind]
  | true =>
   simp only [← Roll.names,g,true_and]
   cases z with | mk b h =>
   cases p with
   | none =>
     cases w : f.incomingPrincipal r none c s (fun _ => id) <;>
       simp [raw,Roll.useCase,g,w,Except.bind,bind,pure,Except.pure,eq_comm]
   | some x =>
     cases w : f.incomingPrincipal r none c s (fun _ => id) <;>
       cases k : f.priceClaims (money x) c s plead <;>
       simp [raw,Roll.useCase,g,w,k,Except.bind,bind,pure,Except.pure,eq_comm]

abbrev Period := Obligations.PerformanceTerm.Schedule
inductive Phase where
  | missing | unresolved | discord | future | stillTime | overdue
  deriving DecidableEq, Repr

def phase (x y : Period) (d : Nat) :=
  if x != y then Phase.discord else match x with
    | .determined w => if w.last < d then Phase.overdue else
      if d < w.first then Phase.future else Phase.stillTime
    | _ => Phase.unresolved

theorem strict (x y d) :
    phase x y d = .overdue ↔ ∃ w, x=.determined w ∧ y=.determined w ∧ w.last < d := by
  by_cases h : x=y
  · subst y
    cases x <;> simp [phase]
    split <;> simp_all
  · simp [phase,h]
    intro w hw
    rintro r
    exact (h (hw.trans r.symm)).elim



def windows (f : File) (p : Bill) (c s : Time) : Except Problem (Period × Period) := do
  let rows ← (Obligations.ClaimTransfer.rowsThrough f.agreement.ref.debt ⟨0,0⟩ c
    p.delivered true).mapError Problem.ledger
  let (state,_) ← f.atTime c s
  let j : Obligations.ReciprocalPerformance.Journal :=
    rows.map (fun e => ⟨.provider,e.time.day,e.event⟩) ++
    state.credited.map (fun (time,amount) => ⟨.customer,time.day,amount⟩)
  let sale ← ((p.terms.deadline .customer).period p.exchange j .customer p.terms.calendar c.day).mapError
    (fun e => Problem.exchange (.deadlineCondition e))
  return (f.debt.exercise.maturity.schedule f.debt.exercise.calendar c.day,sale)

structure View where
  beforeDeliveryReview : Demand
  stage : Phase
  hearing : Option (Claims Person Nat)

def project (v : Raw) (k : Phase) : View :=
  ⟨v.beforeDeliveryReview,k,if k=.overdue then v.hearing else none⟩

def review (f : File) (r : Rights Key Person) (p : Option Bill) (c s : Time) (plead : Bool) :
    Except Problem View := do
  let v ← raw f r p c s plead
  let some x := p | return project v .missing
  let w ← windows f x c s
  return project v (phase w.1 w.2 c.day)

theorem observed (f r p c s plead a) :
    (∃ v, review f r p c s plead=.ok v ∧ v.hearing=some a) ↔
      ∃ x z w, p=some x ∧ raw f r p c s plead=.ok z ∧ z.hearing=some a ∧
        windows f x c s=.ok (.determined w,.determined w) ∧ w.last<c.day := by
  cases p with
  | none =>
    cases h : raw f r none c s plead <;> simp [review,h,project,bind,Except.bind,pure,Except.pure]
  | some x =>
    cases h : raw f r (some x) c s plead <;> simp [review,h,bind,Except.bind,pure,Except.pure]
    cases e : windows f x c s <;> simp [project]
    rename_i b
    cases b with
    | mk l t =>
      simp [strict,and_assoc]
      split <;> simp_all [strict]

open Tests
def audit (sent : Option Nat) (plead := true) (timeBar := false) (key := 21) (special := false) :=
  let f := age (file .release 100 3) (if timeBar then [⟨21,1,7,⟨5,0⟩⟩] else [])
  let p := sent.map (fun n =>
    let m := invoice n key
    {m with delivered:=if n=0 then [] else m.delivered,
            terms:={m.terms with courtWithoutOwnPerformance:=fun side => special && side == .provider}})
  (review f ⟨f.agreement.ref,[]⟩ p ⟨6,0⟩ ⟨10,0⟩ plead).toOption.map fun x =>
    (x.beforeDeliveryReview,x.hearing.map fun a => (a.remaining,a.againstIncoming))

def invoiceFor (n : Nat) : Demand := some ⟨7,1,.perform n⟩

theorem examples :
    audit (some 60) = some (invoiceFor 100,some (100,invoiceFor 60)) ∧
    audit none = some (invoiceFor 100,none) ∧
    audit (some 0) = some (invoiceFor 100,some (100,none)) ∧
    audit (some 100) = some (invoiceFor 100,some (100,invoiceFor 100)) ∧
    audit (some 60) true true = some (none,some (100,none)) ∧
    audit (some 60) true false 22 = none ∧
    audit (some 60) false false 21 true = some (invoiceFor 100,some (100,invoiceFor 100)) ∧
    audit (some 60) true false 21 true = some (invoiceFor 100,some (100,invoiceFor 60)) := by
  repeat' first | apply And.intro | rfl
def ledger (day qty : Nat) (due := 3) (closed := false) :=
  let f := file .release 100 due
  let p := invoice qty
  let q := {p with terms:={p.terms with calendar:=⟨if closed then [3] else []⟩}}
  (review f ⟨f.agreement.ref,[]⟩ (some q) ⟨day,0⟩ ⟨10,0⟩ true).toOption.map fun v =>
    (v.beforeDeliveryReview,v.stage,v.hearing.map (·.againstIncoming))

theorem boundary :
    ledger 3 100=some (invoiceFor 100,.stillTime,none) ∧
    ledger 4 100=some (invoiceFor 100,.overdue,some (invoiceFor 100)) ∧
    ledger 4 60=some (invoiceFor 100,.overdue,some (invoiceFor 60)) ∧
    ledger 4 60 5=some (none,.discord,none) ∧
    ledger 4 60 3 true=some (invoiceFor 100,.discord,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Defence.Price
