import Dogma.Presence



set_option autoImplicit false
namespace Dogma.Deposit
open Parties

structure Office where
  who : Person
  kind : Receiver
  authorizedCourt : Bool
  deriving Repr, DecidableEq

inductive Release where
  | simple
  | title (property : Key)
  | other (condition : Key)
  deriving Repr, DecidableEq

structure Pact where
  debt : Key
  deal : Deal
  debtor : Person
  creditor : Person
  office : Person
  asset : Object
  agreed : Bool
  active : Moment
  trigger : Release
  deriving Repr, DecidableEq

structure File where
  context : Facts
  security : Option Key
  office : Office
  pact : Option Pact
  deriving Repr, DecidableEq

def File.debt (f : File) := f.context.visit.claim.claim
def File.date (f : File) := f.context.visit.moment
def File.subject (f : File) := asset f.debt f.security

theorem money_or_paper (f : File) : f.subject ≠ .other ↔
    (∃ c, f.debt.object = .money c) ∨ ∃ k, f.debt.object = .right k ∧ f.security = some k := by
  unfold File.subject asset
  cases f.debt.object <;> simp

def File.basic (f : File) :=
  f.debt.debtor != f.debt.creditor && f.debt.conduct == .doAct &&
  decide (0 < f.debt.units) && f.context.visit.claim.born.through f.date &&
  f.office.who != f.debt.debtor && f.office.who != f.debt.creditor

def Base (f : File) :=
  f.debt.debtor ≠ f.debt.creditor ∧ f.debt.conduct = .doAct ∧
    0 < f.debt.units ∧ f.context.visit.claim.born.through f.date = true ∧
    f.office.who ≠ f.debt.debtor ∧ f.office.who ≠ f.debt.creditor

theorem basic_iff (f : File) : f.basic = true ↔ Base f := by simp [File.basic,Base,and_assoc]

def agreed (f : File) (p : Pact) := p.agreed && p.debt == f.debt.key && p.deal == f.debt.deal &&
  p.debtor == f.debt.debtor && p.creditor == f.debt.creditor && p.office == f.office.who &&
  p.asset == f.debt.object && p.active.through f.date

def Agreed (f : File) (p : Pact) := p.agreed = true ∧ p.debt = f.debt.key ∧
  p.deal = f.debt.deal ∧ p.debtor = f.debt.debtor ∧ p.creditor = f.debt.creditor ∧
  p.office = f.office.who ∧ p.asset = f.debt.object ∧ p.active.through f.date = true

theorem agreed_iff (f : File) (p : Pact) : agreed f p = true ↔ Agreed f p := by
  simp [agreed,Agreed,and_assoc]

def compulsory (f : File) := f.basic && f.subject != .other && f.office.kind == .notary &&
  f.pact.any (agreed f)

def Mandatory (f : File) := Base f ∧ f.subject ≠ .other ∧ f.office.kind = .notary ∧
  ∃ p, f.pact = some p ∧ Agreed f p

theorem compulsory_iff (f : File) : compulsory f = true ↔ Mandatory f := by
  unfold compulsory Mandatory
  cases f.pact <;> simp [Option.any,basic_iff,agreed_iff,and_assoc]

def byLaw (f : File) := f.basic && usable f.subject f.office.kind f.office.authorizedCourt &&
  !(grounds f.context).isEmpty

def Statutory (f : File) := Base f ∧ Available f.subject f.office.kind f.office.authorizedCourt ∧
  ∃ k, Reason f.context k

theorem byLaw_iff (f : File) : byLaw f = true ↔ Statutory f := by
  have m (xs : List Kind) : (!xs.isEmpty) = true ↔ ∃ x, x ∈ xs := by
    cases xs with
    | nil => simp [List.isEmpty]
    | cons a as => exact ⟨fun _ => ⟨a,List.mem_cons_self _ _⟩,fun _ => rfl⟩
  simp only [byLaw,Statutory,Bool.and_eq_true,basic_iff,usable_iff,m,grounds_iff,and_assoc]

def access (f : File) := byLaw f || compulsory f

theorem access_basis (f : File) : access f = true ↔ Statutory f ∨ Mandatory f := by
  simp [access,byLaw_iff,compulsory_iff]

theorem court (f : File) (h : f.office.kind = .court) (ok : access f = true) :
    f.office.authorizedCourt = true ∧ (∃ k, Reason f.context k) ∧ compulsory f = false := by
  rcases (access_basis f).mp ok with s|c
  · exact ⟨s.2.1.2 h,s.2.2,by simp [compulsory,h]⟩
  · have n := c.2.2.1; rw [h] at n; contradiction

def release (f : File) :=
  if compulsory f then (f.pact.map Pact.trigger).getD .simple else .simple

theorem no_pact (f : File) (h : f.pact = none) :
    compulsory f = false ∧ access f = byLaw f ∧ release f = .simple := by
  simp [access,release,compulsory,h,Option.any]

theorem duties (f : File) (p : Pact) (h : f.pact = some p) (m : Mandatory f) :
    release f = p.trigger := by simp [release,(compulsory_iff f).mpr m,h]

end Dogma.Deposit
