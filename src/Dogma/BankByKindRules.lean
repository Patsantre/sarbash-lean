import Dogma.BankByKind
import Dogma.GuaranteeNotification
import Dogma.GuaranteeEnd

set_option autoImplicit false
namespace Dogma.Guarantee.BankByKind
open Guarantee.Call Guarantee.Review Guarantee.Ledger Guarantee.Settlement





structure Features where
  extraInstrument : Evidence
  extraAddressee : Evidence
  constitutiveEntry : Evidence
  nominalUnit : Option Asset

inductive Property where
  | singleInstrument | principalAlone | receiptAlone | sameUnit | currency
  deriving DecidableEq, Repr

def absent : Evidence → Evidence
  | .yes => .no
  | .no => .yes
  | e => e

def properties (source : Asset → Features) (a : Asset) : Property → Evidence
  | .singleInstrument => absent (source a).extraInstrument
  | .principalAlone => absent (source a).extraAddressee
  | .receiptAlone => absent (source a).constitutiveEntry
  | .sameUnit => Evidence.ofOption ((source a).nominalUnit.map (· == a))
  | .currency => if Unified.monetary a then .yes else .no


inductive Operation where
  | aspect (k : Aspect)
  | dispatch | deadline | examination | ceiling | paymentEnd | reimbursement
  deriving DecidableEq, Repr








def requires : Operation → List Property
  | .dispatch | .deadline => []
  | .aspect .writing | .examination => [.singleInstrument]
  | .aspect .notification => [.principalAlone]
  | .ceiling => [.sameUnit]
  | .aspect .supply | .paymentEnd => [.sameUnit,.receiptAlone]
  | .aspect .interest | .reimbursement => [.currency]

def rules (source : Asset → Features) : Scheme Operation Property :=
  ⟨requires,properties source⟩

structure Case where
  file : Settlement.File
  request : Request
  cut : Moment
  feed : Feed
  source : Asset → Features
  risk : Recourse.Allocation

namespace Case
def asset (c : Case) := c.file.original.object
def mode (c : Case) (r : Operation) := (rules c.source).route c.asset r
def Direct (c : Case) (r : Operation) := (rules c.source).Direct c.asset r

theorem direct_iff (c : Case) (r : Operation) :
    c.mode r=.ordinary ↔ c.Direct r := Scheme.ordinary_iff ..

theorem money (c : Case) (k : Key) (h : c.asset=.money k) (r : Operation) :
    c.mode r=.ordinary := by
  apply (direct_iff ..).mpr
  simp [Direct,Scheme.Direct,Scheme.needs,h,Unified.monetary]

theorem cashRules (c : Case) :
    c.mode (.aspect .interest)=(if Unified.monetary c.asset then .ordinary else .adapt) ∧
    c.mode .reimbursement=c.mode (.aspect .interest) := by
  cases h : Unified.monetary c.asset <;>
    simp [mode,rules,Scheme.route,Scheme.needs,requires,properties,h]



def steps : List Operation :=
  [.dispatch,.deadline,.examination,.ceiling] ++ relevant.map Operation.aspect

def pending (c : Case) : List Operation :=
  steps.filter fun r => c.mode r != .ordinary

theorem pending_iff (c : Case) (r : Operation) :
    r ∈ c.pending ↔ r ∈ steps ∧ ¬ c.Direct r := by
  simp [pending,List.mem_filter,← direct_iff]

theorem ready_iff (c : Case) : c.pending=[] ↔ ∀ r ∈ steps, c.Direct r := by
  constructor
  · intro h r hr
    apply (direct_iff ..).mp
    by_cases k : c.mode r=.ordinary
    · exact k
    · have m := (pending_iff c r).mpr ⟨hr,fun x => k ((direct_iff ..).mpr x)⟩
      simp [h] at m
  · intro h
    cases k : c.pending with
    | nil => rfl
    | cons r rs =>
      have m := (pending_iff c r).mp (by simp [k])
      exact (m.2 (h r m.1)).elim


def Suitable (c : Case) : Prop :=
  (∃ k, c.asset=.money k) ∨
  let x := c.source c.asset
  x.extraInstrument=.no ∧ x.extraAddressee=.no ∧
    x.nominalUnit=some c.asset ∧ x.constitutiveEntry=.no

theorem sameUnit_iff (a : Asset) (u : Option Asset) :
    Evidence.ofOption (u.map (· == a))=.yes ↔ u=some a := by
  cases u <;> simp [Evidence.ofOption]; split <;> simp_all

theorem suitable_iff (c : Case) : c.pending=[] ↔ c.Suitable := by
  rw [ready_iff]
  have inv (e : Evidence) : absent e=.yes ↔ e=.no := by cases e <;> decide
  unfold Suitable
  rw [← Unified.currency]
  cases h : Unified.monetary c.asset <;>
    simp [steps,relevant,Direct,Scheme.Direct,Scheme.needs,rules,h,requires,properties,
      inv,sameUnit_iff,and_assoc,and_comm,and_left_comm]



def flags (c : Case) (k : Aspect) := c.mode (.aspect k) == .ordinary

theorem legacy (c : Case) (k : Aspect) :
    applies c.asset c.request.subject k c.flags=.ordinary ↔
      c.request.subject=c.asset ∧ c.Direct (.aspect k) := by
  rw [compatible_iff]
  simp only [flags,beq_iff_eq,← direct_iff]
  exact and_congr_right fun _ =>
    ⟨fun h => h.elim (fun ⟨u,e⟩ => c.money u e _) id,Or.inr⟩



theorem legacyComplete (c : Case) (m : Aspect → Bool)
    (known : ∀ k ∈ relevant, c.mode (.aspect k) = if m k then .ordinary else .adapt) :
    ordinary c.file c.request m=true ↔
    c.request.subject=c.asset ∧ ∀ k ∈ relevant, c.Direct (.aspect k) := by
  have eq (k : Aspect) (h : k ∈ relevant) : c.flags k=m k := by
    simp only [flags,known k h]
    cases m k <;> rfl
  simp only [ordinary,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h
    have each (k : Aspect) (mem : k ∈ relevant) :
        c.request.subject=c.asset ∧ c.Direct (.aspect k) := by
      apply (legacy ..).mp
      rw [compatible_iff,eq k mem]
      exact (compatible_iff ..).mp (h k mem)
    exact ⟨(each .writing (by decide)).1,fun k u => (each k u).2⟩
  · rintro ⟨z,g⟩ k mem
    rw [compatible_iff,← eq k mem]
    exact (compatible_iff ..).mp ((legacy ..).mpr ⟨z,g k mem⟩)




def limitAt (c : Case) (day : Nat) : Option (Option Nat) :=
  (rules c.source).applyRule c.asset .ceiling
    (fun _ _ d => resolve c.feed d c.file.original.quantity) day

theorem limit_iff (c : Case) (day n : Nat) :
    c.limitAt day=some (some n) ↔
      ((∃ k, c.asset=.money k) ∨ (c.source c.asset).nominalUnit=some c.asset) ∧
      Calculates c.feed day c.file.original.quantity n := by
  rw [limitAt,Scheme.apply_iff,calculates]
  simp [rules,requires,properties,sameUnit_iff]



def documents (c : Case) : Option Bool :=
  if c.mode (.aspect .writing)=.ordinary then
    some (paperwork c.file.original c.file.terms c.request)
  else none

theorem documents_iff (c : Case) (b : Bool) :
    c.documents=some b ↔ c.Direct (.aspect .writing) ∧
      paperwork c.file.original c.file.terms c.request=b := by
  unfold documents
  rw [← direct_iff]
  split <;> simp_all




def notice (c : Case) (ms : List Message) : Option Bool :=
  let g := c.file.original
  let f := c.request
  (arrived f).bind fun u =>
    if c.mode (.aspect .notification)=.ordinary ∧ issuedFor c.file f=true ∧
        f.main.guarantee=g.id ∧ f.main.fromParty=g.parties.named ∧
        f.main.toParty=g.parties.guarantor ∧
        (point f.main.sent).through (point u)=true ∧ (point u).through c.cut=true then
      some (done ⟨g.id,f.main.demand,g.parties.guarantor,g.parties.principal,c.cut⟩
        ms ⟨.notify,point u⟩)
    else none

theorem notice_iff (c : Case) (ms : List Message) :
    c.notice ms=some true ↔
    let g := c.file.original
    let f := c.request
    ∃ u, arrived f=some u ∧ c.Direct (.aspect .notification) ∧ issuedFor c.file f=true ∧
      f.main.guarantee=g.id ∧ f.main.fromParty=g.parties.named ∧
      f.main.toParty=g.parties.guarantor ∧
      (point f.main.sent).through (point u)=true ∧ (point u).through c.cut=true ∧
      ∃ m ∈ ms, m.doc=g.id ∧ m.demand=f.main.demand ∧ m.sender=g.parties.guarantor ∧
        m.recipient=g.parties.principal ∧ (point u).through m.time=true ∧
        m.time.through c.cut=true ∧ Action.notify ∈ m.tasks := by
  simp only [notice,Option.bind_eq_some,← direct_iff]
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  split
  · next h => simp only [Option.some.injEq,done_iff,h.1,h.2.1,h.2.2.1,h.2.2.2.1,
      h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,true_and]
  · next h =>
    exact iff_of_false (by simp) (fun t =>
      h ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1,t.2.2.2.2.2.2.1⟩)



def interest (c : Case) (x : Ceiling.Record) : Option Nat :=
  if c.mode (.aspect .interest)=.ordinary then
    some (Ceiling.accrued {x with money:=Unified.monetary c.asset})
  else none

theorem interest_iff (c : Case) (x : Ceiling.Record) (n : Nat) (positive : 0<n) :
    c.interest x=some n ↔ (∃ k, c.asset=.money k) ∧ x.breach=true ∧ x.delay=true ∧
      (x.penaltyAgreed=false ∨ x.exception=true) ∧ x.interest=n := by
  rw [← Unified.currency,interest,c.cashRules.1]
  cases k : Unified.monetary c.asset <;> simp [Ceiling.accrued_iff _ _ positive,k]

end Case
end Dogma.Guarantee.BankByKind
