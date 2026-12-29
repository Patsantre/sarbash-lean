import Dogma.DefenceCases
import Dogma.PluralFraction
import Dogma.RecourseExamples
import Dogma.Third



set_option autoImplicit false
namespace Dogma.Plural.Active
open JointDuty

structure Debt where
  file : File
  holders : Reasons
  payers : Reasons := {}
  terms : Option Agreement := none
  deriving Repr, DecidableEq

def wholeThing (b : Debt) := b.holders.indivisible || b.payers.indivisible
def reasonsFor (b : Debt) (s : SideKind) : Reasons :=
  let why := if s = .holders then b.holders else b.payers
  {why with indivisible:=wholeThing b}

def active (b : Debt) := determined b.file .holders (reasonsFor b .holders)
def ceiling (b : Debt) (d k : Person) :=
  if active b && external b.file d k then
    limit .externalBasis b.file .payers (reasonsFor b .payers) b.terms d else none

theorem ceiling_iff (b : Debt) (d k n : Nat) :
    ceiling b d k = some n ↔
      active b = true ∧ d ∈ b.file.group.payers.ids ∧ k ∈ b.file.group.holders.ids ∧
      limit .externalBasis b.file .payers (reasonsFor b .payers) b.terms d = some n := by
  simp only [ceiling,← Parties.member_iff,external]
  split <;> simp_all [and_assoc]



def exactCeiling (b : Debt) (d k : Person) :=
  if active b && external b.file d k then
    quota b.file .payers (reasonsFor b .payers) b.terms d else none

theorem assigned (b d k q) : exactCeiling b d k=some q ↔
    active b=true ∧ d∈b.file.group.payers.ids ∧ k∈b.file.group.holders.ids ∧
    Quota b.file .payers (reasonsFor b .payers) b.terms d q := by
  simp only [exactCeiling,←quota_iff,←Parties.member_iff,external]
  split <;> simp_all [and_assoc]

theorem asInteger (b d k n) : ceiling b d k=some n ↔
    ∃ q,exactCeiling b d k=some q ∧ n*q.count=q.total := by
  unfold ceiling exactCeiling
  split
  · exact integral ..
  simp

theorem availableShare (b d k n) (h : ceiling b d k=some n) (positive : 0<n) :
    ∃ q,exactCeiling b d k=some q ∧ 0<q.total := by
  obtain ⟨q,known,e⟩ := (asInteger ..).mp h
  have u := (quota_iff ..).mpr ((assigned ..).mp known).2.2.2
  exact ⟨q,known,e ▸ Nat.mul_pos positive (positiveUnit _ _ _ _ _ _ u)⟩

theorem allAmounts (b d k p q) (h : exactCeiling b d k=some q)
    (m : p∈b.file.group.holders.ids) : exactCeiling b d p=some q := by
  obtain ⟨a,c,_,r⟩ := (assigned ..).mp h
  exact (assigned ..).mpr ⟨a,c,m,r⟩

theorem all_rights (b : Debt) (d k q n : Nat) (h : ceiling b d k = some n)
    (m : q ∈ b.file.group.holders.ids) : ceiling b d q = some n := by
  obtain ⟨a,p,_,l⟩ := (ceiling_iff ..).mp h
  exact (ceiling_iff ..).mpr ⟨a,p,m,l⟩

theorem oneObject (b : Debt) (d k : Person) (frame : Frame b.file)
    (h : b.holders.indivisible = true ∨ b.payers.indivisible = true)
    (buyers : ∃ i ∈ b.file.group.holders.ids, ∃ j ∈ b.file.group.holders.ids, i ≠ j)
    (sellers : ∃ i ∈ b.file.group.payers.ids, ∃ j ∈ b.file.group.payers.ids, i ≠ j)
    (d0 : d ∈ b.file.group.payers.ids) (k0 : k ∈ b.file.group.holders.ids) :
    ceiling b d k = some b.file.face := by
  have both (s : SideKind) : Supported (reasonsFor b s) := by
    exact Or.inr (.inr (.inl (by simpa [reasonsFor,wholeThing] using h)))
  refine (ceiling_iff ..).mpr ⟨(determined_iff ..).mpr ⟨frame,buyers,both _⟩,d0,k0,?_⟩
  exact (limit_iff ..).mpr ⟨frame,d0,.inl ⟨(determined_iff ..).mpr ⟨frame,sellers,both _⟩,rfl⟩⟩

theorem third (b : Debt) (d k : Person) (h : d ∉ b.file.group.payers.ids) :
    ceiling b d k = none := by
  simp [ceiling,external,Parties.member_iff,h]

inductive Title where | rule | commonProperty
  deriving Repr, DecidableEq
def spouse (v : Title) (whole clause : Bool) :=
  let f := {tractor with object:=.thing 9}
  let b : Debt := {file:=f,holders:={agreed:=clause,indivisible:=whole}}
  if v == Title.commonProperty then some f.face else ceiling b 10 21

def several : Debt := {file:={bothSides with face:=100},holders:={agreed:=true}}
theorem people :
    ceiling several 10 20 = some 50 ∧ ceiling several 11 21 = some 50 ∧
    ceiling {several with payers:={agreed:=true}} 11 21 = some 100 ∧
    spouse .rule false false = none ∧ amount tractor .holders none 21 = some 50 ∧ spouse .commonProperty false false = some 100 ∧
    spouse .rule true false = some 100 ∧ spouse .rule false true = some 100 := by decide

def campers : Debt := {file:=vehicle,holders:={indivisible:=true}}
theorem camperRights :
    ceiling campers 10 20 = some 1 ∧ ceiling campers 10 21 = some 1 ∧
    ceiling campers 11 20 = some 1 ∧ ceiling campers 11 21 = some 1 ∧
    ceiling {campers with holders:={},payers:={indivisible:=true}} 11 21 = some 1 ∧
    ceiling {campers with file:={vehicle with face:=100}} 11 21 = some 100 ∧
    ceiling {several with holders:={agreed:=true}} 11 21 = some 50 ∧
    ceiling campers 12 21 = none := by decide

structure Stay where
  who : List Person
  given : Moment
  untilTime : Moment
  effective : Bool
  which : Key
  deal : Deal
  debtor : Person
  deriving Repr, DecidableEq

structure FileAt where
  debt : Debt
  due : Moment
  extensions : List Stay := []
  accelerated : Option Moment := none
  deriving Repr, DecidableEq

def defers (a : FileAt) (d k : Person) (t : Moment) (s : Stay) :=
  s.which == a.debt.file.key && s.deal == a.debt.file.deal && s.debtor == d && s.effective &&
    decide (k ∈ s.who) && s.given.through t && t.earlier s.untilTime

def late (a : FileAt) (d k : Person) (t : Moment) :=
  a.extensions.any (defers a d k t) && !a.accelerated.any (fun now => now.through t)

theorem late_iff (a : FileAt) (d k : Person) (t : Moment) :
    late a d k t = true ↔
      (∃ s ∈ a.extensions, s.which = a.debt.file.key ∧ s.deal = a.debt.file.deal ∧ s.debtor = d ∧
        s.effective = true ∧ k ∈ s.who ∧ s.given.through t = true ∧ t.earlier s.untilTime = true) ∧
      ¬∃ u, a.accelerated = some u ∧ u.through t = true := by
  unfold late
  cases a.accelerated <;> simp [defers,List.any_eq_true,Option.any,and_assoc]

theorem other (a : FileAt) (d k : Person) (t : Moment)
    (h : ∀ s ∈ a.extensions, k ∉ s.who) : late a d k t = false := by
  rw [←Bool.not_eq_true,late_iff]
  rintro ⟨⟨s,w,_,_,_,_,p,_⟩,_⟩
  exact h s w p

structure Call where
  key : Key
  creditor : Person
  debtor : Person
  deriving Repr, DecidableEq

abbrev Letter := Item Call


def live (a : FileAt) (d : Person) (cut : Moment) (e : Letter) :=
  e.what.key == a.debt.file.key && e.deal == a.debt.file.deal && d == e.what.debtor &&
    (exactCeiling a.debt d e.what.creditor).any (fun q => decide (0 < q.total)) &&
    a.due.through e.time && e.time.earlier cut && !late a d e.what.creditor e.time

theorem live_iff (a : FileAt) (d : Person) (cut : Moment) (e : Letter) :
    live a d cut e = true ↔
      e.what.key = a.debt.file.key ∧ e.deal = a.debt.file.deal ∧ d = e.what.debtor ∧
      (∃ q, exactCeiling a.debt d e.what.creditor = some q ∧ 0 < q.total) ∧
      a.due.through e.time = true ∧ e.time.earlier cut = true ∧
      late a d e.what.creditor e.time = false := by
  unfold live
  cases exactCeiling a.debt d e.what.creditor <;> simp [Option.any,and_assoc]

end Dogma.Plural.Active
