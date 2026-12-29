import Dogma.TakeoverOrder





set_option autoImplicit false

namespace Dogma.Assumption.Takeover.InKindNext
open Secondary Secondary.Means.Instant
open Secondary.Means.Instant.Presentation.Prefix (Outcome)
open Offset


def primary (x : Case) (kind : Key) (t : Moment) :=
  if x.text.subject.object == .thing kind then (start x t).map (switched x) else none

theorem primary_iff (x kind t r) :
    primary x kind t = some r ↔ x.text.subject.object = .thing kind ∧
      ∃ d, Opened x t d ∧ switched x d = r := by
  by_cases k : x.text.subject.object = .thing kind <;>
    simp [primary,k,Option.map_eq_some',started]

theorem duty (x kind t r) (h : primary x kind t = some r) :
    Owes r.debt x.text.ref.incoming x.text.ref.creditor .doAct (.thing kind) x.text.subject.units ∧
    r.debt.key = x.text.ref.debt ∧ r.debt.deal = x.text.ref.contract ∧
    r.additional = x.text.ref.original ∧ Established .citation r t ∧
    r.opened.through t = true := by
  obtain ⟨g,d,h₁,rfl⟩ := (primary_iff ..).mp h
  have hs := (started ..).mpr h₁
  obtain ⟨a,b,c,u,_⟩ := follows _ _ _ hs
  obtain ⟨k,l,_,_,act,_⟩ := h₁.2.1.1
  have mode := act.resolve_right (by simp [h₁.1])
  exact ⟨⟨b,c,mode,g,rfl⟩,k,l,a,(after _ _ _ hs).2.2.2,u⟩



structure Writ where
  sender : Person
  against : Person
  debt : Key
  first : Key
  kind : Key
  amount : Nat
  deriving DecidableEq, Repr

abbrev Letter := Item Writ

structure File where
  agreement : Case
  sources : Takeover.Order.Sources
  view : View
  book : Docket
  second : Letter
  complete : Evidence

abbrev File.first (f : File) := f.book.history.request
abbrev File.cut (f : File) := f.second.time
abbrev File.n (f : File) := f.second.what.amount
abbrev File.mail (f : File) := visibleHistory f.book.history f.cut
abbrev File.opening (f : File) := Presentation.Prefix.opening f.book


def noAccount (t : Moment) : Bank :=
  ⟨⟨0,0,0,0,0,0,t,.no⟩,⟨0,0,0,t,0⟩⟩

def File.rest (f : File) : Docket :=
  {Presentation.Prefix.residual f.book with bank := noAccount f.cut}



def distinctAt (d : Letter) (e : Register.Event) :=
  e.time.earlier d.time && e.uid != d.uid &&
    match e.what with
    | .payment _ => true
    | .delivery i _ => i != d.uid

def Apart (d : Letter) (e : Register.Event) :=
  e.time.earlier d.time = true ∧ e.uid ≠ d.uid ∧
  ∀ i p, e.what = .delivery i p → i ≠ d.uid

theorem apart_iff (d e) : distinctAt d e = true ↔ Apart d e := by
  cases k : e.what <;> simp [distinctAt,Apart,k,and_assoc]

def matchesCase (f : File) :=
  let a := f.book
  let b := a.relation.debt
  let d := f.second
  d.deal == b.deal && d.what.sender == b.creditor && d.what.against == a.relation.additional &&
    d.what.debt == b.key && d.what.first == f.first.uid && b.object == .thing d.what.kind &&
    decide (0 < f.n) && fresh f.mail d.uid && f.first.time.earlier f.cut &&
    f.mail.answer.all (fun r => r.time != f.cut && r.what.received != some f.cut) &&
    (Register.through a.entries f.cut).all (distinctAt d) &&
    !(a.papers d.uid).any (fun e => e.time.through f.cut)

def Address (f : File) :=
  let b := f.book.relation.debt
  let d := f.second
  d.deal = b.deal ∧ d.what.sender = b.creditor ∧ d.what.against = f.book.relation.additional ∧
    d.what.debt = b.key ∧ d.what.first = f.first.uid ∧ b.object = .thing d.what.kind ∧
    0 < f.n ∧ f.mail.request.uid ≠ d.uid ∧ f.first.time.earlier f.cut = true ∧
    (∀ r, f.mail.answer = some r → r.uid ≠ d.uid ∧ r.time ≠ f.cut ∧ r.what.received ≠ some f.cut) ∧
    (∀ e ∈ Register.through f.book.entries f.cut, Apart d e) ∧
    ¬ ∃ p, f.book.papers d.uid = some p ∧ p.time.through f.cut = true

theorem address_iff (f) : matchesCase f = true ↔ Address f := by
  cases h : f.mail.answer <;> cases g : f.book.papers f.second.uid <;>
    simp [matchesCase,Address,fresh,h,g,Option.any,Option.all,List.all_eq_true,apart_iff,and_assoc]
  all_goals intros; exact and_left_comm



def priorOK (f : File) :=
  let a := f.book
  Trace.ordered (Register.through a.entries f.cut) &&
    (Presentation.Prefix.prior a).all (fun e =>
      Presentation.Prefix.payment a e && fresh f.mail e.uid &&
        !(a.papers e.uid).any (fun p => p.time.through f.cut))

def Prior (f : File) :=
  Trace.Admissible (Register.through f.book.entries f.cut) ∧
  ∀ e ∈ Presentation.Prefix.prior f.book,
    f.book.facts.birth.through e.time = true ∧ e.time.earlier f.first.time = true ∧
    (∃ y, e.what = .payment y ∧ Qualifies f.book.relation.debt ⟨e.uid,e.deal,e.time,y⟩) ∧
    fresh f.mail e.uid = true ∧ (f.book.papers e.uid).any (fun p => p.time.through f.cut) = false

theorem prior_iff (f) : priorOK f = true ↔ Prior f := by
  simp [priorOK,Prior,Presentation.Prefix.entered,Trace.ordered_iff,List.all_eq_true,and_assoc,
    File.first]

def timely (f : File) :=
  match f.book.facts.principal.term with
  | .on u => f.book.facts.birth.through u && addressed f.book.relation u f.cut f.first
  | _ => false

def Timely (f : File) :=
  ∃ u, f.book.facts.principal.term = .on u ∧ f.book.facts.birth.through u = true ∧
    addressed f.book.relation u f.cut f.first = true

theorem timely_iff (f) : timely f = true ↔ Timely f := by
  cases k : f.book.facts.principal.term <;> simp [timely,Timely,k]

def ready (f : File) :=
  f.complete == .yes && f.book.facts.right == .yes &&
    f.book.relation.debt == f.book.facts.principal.b &&
    timely f && matchesCase f && priorOK f

def Valid (f : File) :=
  f.complete = .yes ∧ f.book.facts.right = .yes ∧
    f.book.relation.debt = f.book.facts.principal.b ∧ Timely f ∧ Address f ∧ Prior f

theorem ready_iff (f) : ready f = true ↔ Valid f := by
  simp [ready,Valid,timely_iff,address_iff,prior_iff,and_assoc]


def ordinary (f : File) : Option Outcome :=
  if ready f then
    if f.opening.openAmount = 0 then some (.spent f.opening.extra)
    else if f.opening.openAmount < f.first.what.amount then some (.oversized f.opening.openAmount)
    else (ask f.view f.rest f.cut f.n).map Outcome.assessed
  else none

def question (f : File) :=
  if belongs f.agreement f.book f.cut then
    some (Takeover.Order.screen f.sources f.book f.cut (ordinary f))
  else none

theorem bank_irrelevant (f : File) (b : Bank) :
    question {f with book := {f.book with bank := b}} = question f := rfl

def General (f : File) :=
  Chain f.agreement f.book f.cut ∧ Takeover.Order.Applies f.sources f.book f.cut ∧ Valid f

def Within (f : File) :=
  General f ∧ 0 < f.opening.openAmount ∧ f.first.what.amount ≤ f.opening.openAmount

theorem route_iff (f z) : question f = some (.ordinary z) ↔
    Chain f.agreement f.book f.cut ∧ Takeover.Order.Applies f.sources f.book f.cut ∧
    ordinary f = z := by
  cases k : belongs f.agreement f.book f.cut <;>
    simp [question,←linked,k,Takeover.Order.procedure]

theorem spent_iff (f n) : question f = some (.ordinary (some (.spent n))) ↔
    General f ∧ f.opening.openAmount = 0 ∧ f.opening.extra = n := by
  rw [route_iff]
  cases e : ask f.view f.rest f.cut f.n <;>
    by_cases h : f.opening.openAmount = 0 <;>
    by_cases g : f.opening.openAmount < f.first.what.amount <;>
    simp [ordinary,General,←ready_iff,h,g,e,and_assoc]

theorem oversized_iff (f n) : question f = some (.ordinary (some (.oversized n))) ↔
    General f ∧ 0 < f.opening.openAmount ∧ f.opening.openAmount < f.first.what.amount ∧
    f.opening.openAmount = n := by
  rw [route_iff]
  cases e : ask f.view f.rest f.cut f.n <;>
    by_cases h : f.opening.openAmount = 0 <;>
    by_cases g : f.opening.openAmount < f.first.what.amount <;>
    simp [ordinary,General,←ready_iff,h,g,e,and_assoc,Nat.pos_iff_ne_zero]

theorem assessed_iff (f e) : question f = some (.ordinary (some (.assessed e))) ↔
    Within f ∧ ask f.view f.rest f.cut f.n = some e := by
  rw [route_iff]
  by_cases h : f.opening.openAmount = 0 <;>
    by_cases g : f.opening.openAmount < f.first.what.amount <;>
    simp [ordinary,Within,General,←ready_iff,h,g,and_assoc,Nat.pos_iff_ne_zero,←Nat.not_lt]
  cases ask f.view f.rest f.cut f.n <;> simp

end Dogma.Assumption.Takeover.InKindNext
