import Dogma.AssumedThirdSurety




set_option autoImplicit false
namespace Dogma.Assumption.Protection.Backup.Funding
open Obligations.DebtAssumption
open Life.Surety
open Personal.NewParty
abbrev Promise := Obligations.Surety.Terms Key Person
abbrev Receipt := Obligations.Surety.Receipt Key

inductive Cap where | outstanding | fixed deriving DecidableEq
structure Terms where
  kind : Cap
  contract : Promise
  principalBefore : Nat
  paidElsewhere : Nat
  verified : Evidence

structure Context where
  file : File
  notice : Papers
  text : Terms
  membership : Membership
  timing : Clock
  rule : OldReading



def span (active : Nat → Bool) (first : Nat) : Nat → Bool
  | 0 => active first
  | n+1 => span active first n && active (first+n+1)

theorem span_iff (active first n) :
    span active first n=true ↔ ∀ i,first≤i → i≤first+n → active i=true := by
  induction n with
  | zero =>
    simp only [span,Nat.add_zero]
    exact ⟨fun h i l u => (Nat.le_antisymm l u) ▸ h,fun h => h first (Nat.le_refl _) (Nat.le_refl _)⟩
  | succ n ih =>
    rw [span,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨k,b⟩ i l u
      by_cases z : i=first+n+1
      · exact z.symm ▸ b
      exact k i l (by omega)
    intro h
    exact ⟨fun i l u => h i l (by omega),h _ (by omega) (by omega)⟩

def continuous (c : Context) :=
  let d := c.file.security.validFrom.day
  let t := c.file.atTime.day
  decide (d≤t) && span c.text.contract.activeOn d (t-d)

def During (c : Context) :=
  c.file.security.validFrom.day≤c.file.atTime.day ∧
  ∀ i,c.file.security.validFrom.day≤i → i≤c.file.atTime.day → c.text.contract.activeOn i=true

theorem period (c) : continuous c=true ↔ During c := by
  simp only [continuous,During,Bool.and_eq_true,decide_eq_true_eq,span_iff]
  apply and_congr_right
  intro h
  rw [Nat.add_sub_of_le h]

def identified (c : Context) :=
  let b := c.file.security
  let p := c.text.contract
  let r := b.ref
  p.check.toOption.isSome && p.id==b.id && p.surety==b.provider &&
    p.debtor==r.original && p.creditor==r.creditor && p.effectiveFrom==b.validFrom.day &&
    continuous c && p.covers .principal && c.text.verified==.yes &&
    c.file.record.debt.claim.monetary &&
    (match p.scope with | .specified k => k==r.debt | _ => false)

def Identified (c : Context) :=
  let b := c.file.security
  let p := c.text.contract
  let r := b.ref
  p.check=.ok () ∧ p.id=b.id ∧ p.surety=b.provider ∧ p.debtor=r.original ∧
    p.creditor=r.creditor ∧ p.effectiveFrom=b.validFrom.day ∧
    During c ∧ p.covers .principal=true ∧ c.text.verified=.yes ∧
    c.file.record.debt.claim.monetary=true ∧ p.scope=.specified r.debt

theorem document (c) : identified c=true ↔ Identified c := by
  cases h : c.text.contract.check <;> cases k : c.text.contract.scope <;>
    simp [identified,Identified,h,k,Except.toOption,period,and_assoc]

def state (c : Context) (x : File) := title c.membership c.timing c.rule x c.notice



def authorized (c : Context) (e : Payment) :=
  let b := c.file.security
  let old := e.forParty==b.ref.original
  let newParty := e.forParty==b.ref.incoming
  if e.time.before (Cession.Archive.clock c.notice.course.transfer) then old
  else (state c {c.file with atTime:=⟨e.time.day,e.time.withinDay⟩}).any fun a =>
    (old && a.previous==some true) || (newParty && a.incoming==some true)

def inScope (c : Context) (e : Payment) :=
  let b := c.file.security
  e.receipt.under==some b.id && decide (0<e.receipt.amount)
def correct (c : Context) (e : Payment) :=
  let b := c.file.security
  e.payer==b.provider && e.receipt.debt==b.ref.debt && e.receipt.day==e.time.day &&
    e.receipt.part==.principal && !e.time.before b.validFrom &&
    !(whenAt c.file).before e.time && c.text.contract.activeOn e.time.day && authorized c e

def checked (c : Context) : Option (List Receipt) := do
  let .ok (s,_) := current c.file | none
  guard (decide (c.file.security.provider ∉ s.carriedWithoutCapacity))
  let items := s.thirdSuretyPayments.filter (inScope c)
  guard (items.all (correct c))
  return items.map ThirdSuretyPayment.receipt

def Entries (c : Context) (ls : List Receipt) :=
  ∃ s d,current c.file=.ok (s,d) ∧
   c.file.security.provider∉s.carriedWithoutCapacity ∧
   (∀ e,e∈s.thirdSuretyPayments → inScope c e=true → correct c e=true) ∧
   (s.thirdSuretyPayments.filter (inScope c)).map ThirdSuretyPayment.receipt=ls

theorem selected (c ls) : checked c=some ls ↔ Entries c ls := by
  cases h : current c.file with
  | error e => simp [checked,h,Entries]
  | ok z =>
    rcases z with ⟨s,d⟩
    simp [checked,Entries,h,guard,List.all_eq_true,List.mem_filter,and_assoc]

theorem charged (c ls r) (ok : checked c=some ls) (mem : r∈ls) :
    r.under=some c.file.security.id ∧ r.debt=c.file.security.ref.debt ∧ 0<r.amount ∧
    ∃ e : Payment,r=e.receipt ∧ e.payer=c.file.security.provider ∧ authorized c e=true := by
  obtain ⟨s,_,_,_,good,rfl⟩ := (selected ..).mp ok
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨m,k⟩ := List.mem_filter.mp h
  have g := good e m k
  simp [inScope,and_assoc] at k
  simp [correct,and_assoc] at g
  exact ⟨k.1,g.2.1,k.2,e,rfl,g.1,g.2.2.2.2.2.2.2⟩
end Dogma.Assumption.Protection.Backup.Funding
