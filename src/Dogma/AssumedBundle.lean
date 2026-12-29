import Dogma.AssumedRoll
import Dogma.AssumedDocuments


set_option autoImplicit false
namespace Dogma.Assumption.ScopeOfRight
open Obligations.DebtAssumption
open Defence (Time)
open Obligations.ClaimTransfer (Entry)
abbrev Charge := Entry Key (Posting Key Person Nat)
abbrev Period := InterestPeriod Key Person
abbrev Call := EarlyCall Key Person

structure Packet where
  file : Defence.File
  rights : Catalog
  document : Side
  period : Period
  call : Option Call
  cut : Time
  known : Time
  certified : List Charge



def counts (p : Period) (y : Charge) :=
  match y.event with
  | .interestPaid k _ _ _ _ => k==p.id && decide (p.fromExclusive < y.time.day)
  | _ => false

def PeriodPayment (p : Period) (y : Charge) :=
  ∃ a b item n,y.event=.interestPaid p.id a b item n ∧ p.fromExclusive < y.time.day

theorem counted (p y) : counts p y=true ↔ PeriodPayment p y := by
  cases h : y.event <;> simp [counts,PeriodPayment,h]

def covered (x : Packet) (rows : List Charge) :=
  rows.all fun y => !counts x.period y || decide (y∈x.certified)

theorem confirmed (x ys) : covered x ys=true ↔
    ∀ y∈ys,PeriodPayment x.period y → y∈x.certified := by
  simp only [covered,List.all_eq_true]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  rw [← counted]
  cases counts x.period y <;> simp

def interest (x : Packet) : Except Problem (InterestPosition Person Nat) := do
  let ys ← x.file.rows x.cut
  if covered x ys then x.file.interestPosition x.rights x.period x.cut x.known (fun _ => id)
  else .error .evidence

theorem authenticated (x z) :
    interest x=.ok z ↔
    (∃ ys,x.file.rows x.cut=.ok ys ∧ ∀ y∈ys,PeriodPayment x.period y → y∈x.certified) ∧
      x.file.interestPosition x.rights x.period x.cut x.known (fun _ => id)=.ok z := by
  cases h : x.file.rows x.cut with
  | error e => simp [interest,h,Except.bind,bind]
  | ok ys =>
    cases j : covered x ys <;> simp [interest,h,Except.bind,bind,←confirmed,j]

structure Reply where
  principal : Except Problem (Option Duty)
  act : Except Problem (Option Duty)
  accrued : Except Problem (InterestPosition Person Nat)
  called : Except Problem (Option Duty)

def raw (x : Packet) : Reply :=
  ⟨x.file.incomingPrincipal x.rights none x.cut x.known (fun _ => id),
   x.file.incomingAct x.rights x.document x.cut x.known,
   interest x,
   x.file.incomingPrincipal x.rights x.call x.cut x.known (fun _ => id)⟩

def declined : Reply :=
  ⟨.error .parties,.error .parties,.error .parties,.error .parties⟩
def read (x : Packet) := if Roll.clear x.file x.cut then raw x else declined

theorem decision (x : Packet) :
    read x=if Roll.clear x.file x.cut then raw x else declined := rfl

theorem regular (x : Packet) (a : Claims Person Nat)
    (scope : Roll.AtDate x.file x.cut)
    (ok : x.file.claims x.cut x.known (fun _ => id)=.ok a)
    (ref : x.rights.ref=x.file.agreement.ref) :
    (read x).principal=.ok a.againstIncoming := by
  simp [read,raw,(Roll.names ..).mpr scope,Obligations.DebtAssumption.File.incomingPrincipal,ok,ref,
    bind,Except.bind,pure,Except.pure]

theorem unrelated (x : Packet) (y : Catalog)
    (ref : x.rights.ref=x.file.agreement.ref) (rf : y.ref=x.file.agreement.ref)
    (ok : OnFile x.file x.document) (h : Same x.rights y (.act x.document.id))
    (z : Running Key Person x.file.debt.claim.quantity) (d : Decision)
    (u : x.file.atTime x.cut x.known=.ok (z,d))
    (a : Claims Person Nat) (r : x.file.claims x.cut x.known (fun _ => id)=.ok a) :
    (read x).principal=(read {x with rights:=y}).principal ∧
    (read x).act=(read {x with rights:=y}).act := by
  cases k : Roll.clear x.file x.cut with
  | false => simp [read,k]
  | true =>
    have l := (Roll.names ..).mp k
    refine ⟨(regular x a l r ref).trans (regular {x with rights:=y} a l r rf).symm,?_⟩
    simp only [read,k,if_true,raw]
    exact fixed _ _ _ _ _ _ _ _ u ref rf ok h
end Dogma.Assumption.ScopeOfRight
