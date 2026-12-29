import Dogma.Lodging



set_option autoImplicit false
namespace Dogma.Deposit

structure Contribution where
  receipt : Item Delivery
  forWhom : Person
  accepted : Bool
  deriving Repr, DecidableEq

def File.towards (f : File) := {f.debt with creditor:=f.office.who}

def deposited (f : File) (d : Contribution) :=
  d.accepted && d.forWhom == f.debt.creditor && d.receipt.time == f.date &&
    f.towards.direct d.receipt && d.receipt.what.units == f.debt.units

def InHands (f : File) (d : Contribution) :=
  d.accepted = true ∧ d.forWhom = f.debt.creditor ∧ d.receipt.time = f.date ∧
    Qualifies f.towards d.receipt ∧ d.receipt.what.units = f.debt.units

theorem deposited_iff (f : File) (d : Contribution) :
    deposited f d = true ↔ InHands f d := by
  simp [deposited,InHands,direct_iff,and_assoc]

def effect (f : File) (d : Contribution) (t : Moment) :=
  access f && deposited f d && d.receipt.time.through t

def Effective (f : File) (d : Contribution) (t : Moment) :=
  (Statutory f ∨ Mandatory f) ∧ InHands f d ∧ d.receipt.time.through t = true

theorem effect_iff (f : File) (d : Contribution) (t : Moment) :
    effect f d t = true ↔ Effective f d t := by
  simp [effect,Effective,access_basis,deposited_iff,and_assoc]

def creditedAtEntry (f : File) (d : Contribution) (t : Moment) :=
  if effect f d t then f.debt.units else 0

theorem credit_iff (f : File) (d : Contribution) (t : Moment) (n : Nat) :
    creditedAtEntry f d t = n ↔
      (Effective f d t ∧ f.debt.units = n) ∨ (¬Effective f d t ∧ 0 = n) := by
  unfold creditedAtEntry
  rw [← effect_iff]
  cases effect f d t <;> simp

theorem not_paid_directly (f : File) (d : Contribution) (t : Moment)
    (h : effect f d t = true) : f.debt.direct d.receipt = false := by
  obtain ⟨s,u,_⟩ := (effect_iff _ _ _).mp h
  have b : Base f := s.elim (fun g => g.1) (fun g => g.1)
  have e : f.office.who = d.receipt.what.recipient := u.2.2.2.1.2.2.1.2.1
  apply wrong_recipient
  rw [← e]
  exact b.2.2.2.2.2

theorem both (f : File) (d : Contribution) (t : Moment) (s : Statutory f) (m : Mandatory f)
    (u : InHands f d) (v : d.receipt.time.through t = true) :
    creditedAtEntry f d t = f.debt.units ∧
      (Statutory f ∧ Mandatory f) ∧ creditedAtEntry f d t ≠ f.debt.units + f.debt.units := by
  have w := (credit_iff f d t _).mpr (Or.inl ⟨⟨Or.inl s,u,v⟩,rfl⟩)
  exact ⟨w,⟨s,m⟩,by have l := s.1.2.2.1; omega⟩

end Dogma.Deposit
