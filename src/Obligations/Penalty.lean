import Obligations.Security
import Obligations.CurrencyClause




namespace Obligations.Penalty
open Security CurrencyClause
variable {Id Party Act : Type}

structure Tariff where
  fine : Nat := 0
  dailyBps : Nat := 0
  totalCap : Option Nat := none
  deriving DecidableEq

def Tariff.scaledAt (t : Tariff) (baseSum : Nat) : Nat :=
  let amount := t.fine * 10000 + baseSum * t.dailyBps
  t.totalCap.elim amount (fun cap => min amount (cap * 10000))





def Tariff.boundedBy (a b : Tariff) : Bool :=
  let within := fun base => decide (a.scaledAt base ≤ b.scaledAt base)
  within 0 && (a.dailyBps == 0 || match a.totalCap with
    | none => b.totalCap.isNone && a.dailyBps ≤ b.dailyBps
    | some cap =>
      let last := (cap - a.fine) * 10000 / a.dailyBps
      within last && within (last + 1))

inductive Writing where
  | oral | signedDocument | exchangeEstablishingWrittenAgreement
  deriving DecidableEq

structure Clause (Id : Type) where
  debtId : Id
  form : Writing
  agreedForThisBreach : Bool
  otherwiseValid : Bool := true
  forContract : Bool := true
  forRestitution : Bool := false
  tariff : Tariff

def Clause.instrument (c : Clause Id) : Instrument Id where
  securedId := c.debtId
  method := .penalty
  effective := c.form != .oral && c.agreedForThisBreach && c.otherwiseValid
  penaltyAgreedForRestitution := c.forRestitution
  penaltyAgreedForContract := c.forContract



structure Statutory where
  tariff : Tariff
  increaseAllowed : Bool

inductive Origin where
  | contract | statute | increasedStatute
  deriving DecidableEq

structure Selected where
  origin : Origin
  tariff : Tariff
  deriving DecidableEq

inductive Issue where
  | incomparableTariffs | liabilityUnresolved | roundingNeeded
  deriving DecidableEq

def select [DecidableEq Id] (debt : Id) (basis : Basis) (law : Option Statutory)
    (agreement : Option (Clause Id)) : Except Issue (Option Selected) := do
  let agreed := agreement.bind fun c => if c.instrument.recognizes debt basis then some c.tariff else none
  match law, agreed with
  | none, none => return none
  | none, some t => return some ⟨.contract, t⟩
  | some l, none => return some ⟨.statute, l.tariff⟩
  | some l, some t =>
    if !l.increaseAllowed || t.boundedBy l.tariff
    then return some ⟨.statute, l.tariff⟩
    if l.tariff.boundedBy t
    then return some ⟨.increasedStatute, t⟩
    throw .incomparableTariffs

inductive Liability where
  | liable | excused | unknown
  deriving DecidableEq

inductive Regime where | fault | businessDefault deriving DecidableEq




def liability (regime : Regime) (noFaultProved forceMajeureProved creditorPrevented : Bool) :
    Liability :=
  if creditorPrevented || forceMajeureProved || (regime = .fault && noFaultProved) then .excused
  else .liable

structure Incident (Id Party : Type) where
  debtId : Id
  debtor : Party
  creditor : Party
  basis : Basis


  breachOn : Nat → Option Nat
  responsibleOn : Nat → Liability

private def overdueAtStart (dueAtClose : Nat → Nat) : Nat → Option Nat
  | 0 => none
  | day + 1 =>
    let due := dueAtClose day
    if due = 0 then none else some due

def installmentDelay (a : Installments Id Party) (responsible : Nat → Liability) : Incident Id Party :=
  ⟨a.id, a.debtor, a.creditor, .contract, overdueAtStart (fun day => (a.position day).due), responsible⟩




def loanDelay (a : Installments Id Party) (status : LoanStatus) (cal : PerformanceTerm.Calendar)
    (responsible : Nat → Liability) : Incident Id Party :=
  match status with
  | .binding => installmentDelay a responsible
  | .invalid term =>
    ⟨a.id, a.debtor, a.creditor, .restitution,
      overdueAtStart (fun day => (loanPosition a (.invalid term) cal day).due), responsible⟩



def Incident.adjustMoneyBase (i : Incident Id Party) (first last : Nat)
    (adjust : Nat → Nat → Liability → Except ε Nat) : Except ε (Incident Id Party) := do
  let mut days := []
  for day in [first:last+1] do
    let some opening := i.breachOn day | continue
    let status := i.responsibleOn day
    let base ← adjust day opening status
    days := (day,(base,if base == 0 then Liability.excused else status)) :: days
  return {i with
    breachOn := fun day => (days.lookup day).map Prod.fst
    responsibleOn := fun day => ((days.lookup day).map Prod.snd).getD .unknown}

structure Period where


  firstDay : Nat
  lastDay : Option Nat := none

structure Bounds where
  confirmed : Nominal
  possible : Nominal
  deriving DecidableEq

structure Violations where
  occurred : Bool
  baseSum : Nat

def priced (t : Tariff) (v : Violations) : Nominal :=
  .reduced (if v.occurred then t.scaledAt v.baseSum else 0) 10000 (by decide)

def Incident.bases (b : Incident Id Party) (period : Period) (asOf : Nat)
    (includeUnresolved : Bool) : Violations :=
  let last := period.lastDay.elim asOf (min asOf)
  (List.range (last + 1 - period.firstDay)).foldl (init := ⟨false,0⟩) fun acc offset =>
    let day := period.firstDay + offset
    match b.breachOn day with
    | none => acc
    | some base =>
      match b.responsibleOn day with
      | .liable => ⟨true, acc.baseSum + base⟩
      | .unknown => if includeUnresolved then ⟨true, acc.baseSum + base⟩ else acc
      | .excused => acc

def Incident.assess (b : Incident Id Party) (selected : Selected) (period : Period)
    (asOf : Nat) : Bounds :=
  ⟨priced selected.tariff (b.bases period asOf false),
   priced selected.tariff (b.bases period asOf true)⟩



theorem Incident.fixedOnDay (i : Incident Id Party) (origin : Origin) (n day base : Nat)
    (breach : i.breachOn day = some base) (liable : i.responsibleOn day = .liable) :
    i.assess ⟨origin,⟨n,0,none⟩⟩ ⟨day,none⟩ day =
      ⟨Nominal.reduced (n * 10000) 10000 (by decide), Nominal.reduced (n * 10000) 10000 (by decide)⟩ := by
  have one : day + 1 - day = 1 := by omega
  have singleton : List.range 1 = [0] := rfl
  simp [Incident.assess,Incident.bases,priced,Tariff.scaledAt,Option.elim,one,singleton,
    List.foldl,breach,liable]

def Bounds.amount (b : Bounds) (rounding : Rounding) : Except Issue Nat := do
  let lo ← (b.confirmed.quote .one rounding).mapError fun _ => Issue.roundingNeeded
  let hi ← (b.possible.quote .one rounding).mapError fun _ => Issue.roundingNeeded
  if lo = hi then return lo else throw .liabilityUnresolved

structure Accrued where
  origin : Origin
  amount : Nat
  deriving DecidableEq



def Incident.accrued [DecidableEq Id] (b : Incident Id Party) (law : Option Statutory)
    (contract : Option (Clause Id)) (period : Period) (asOf : Nat) (rounding := Rounding.exact) :
    Except Issue (Option Accrued) := do
  let some chosen ← select b.debtId b.basis law contract | return none
  let amount ← (b.assess chosen period asOf).amount rounding
  return some ⟨chosen.origin, amount⟩

theorem oralClauseCannotDisplaceStatute [DecidableEq Id] (c : Clause Id) (debt : Id)
    (basis : Basis) (law : Statutory) (oral : c.form = .oral) :
    select debt basis (some law) (some c) = .ok (some ⟨.statute,law.tariff⟩) := by
  simp [select, Clause.instrument, Instrument.recognizes, oral, Option.bind, pure, Except.pure]

end Obligations.Penalty
