import Dogma.PartialDestinationDates
set_option autoImplicit false
namespace Dogma.Personal.Cash.PartialDestination.Dates
open Destination Designation

def firstAt (i : Input) (v : Reading) (s : Signal) :=
  if checkDate i then first (project i) v s else none

def chooseAt (i : Input) (v : Reading) (s : Signal) :=
  if checkDate i then choose (project i) v s else none

def postAt (i : Input) (v : Reading) (s : Signal) :=
  if checkDate i then post (project i) v s else none

theorem guarded {α : Type} (i) (b : Option α) (z : α) :
    (if checkDate i then b else none)=some z ↔ Supported i ∧ b=some z := by
  rw [←supported]
  split <;> simp_all

theorem firstNamed (i v m e n q) :
    firstAt i v (.only m)=some (.recorded .appointed [⟨e,n⟩] q) ↔
      Supported i ∧ Directed i v m e ∧ n=min i.cash.units e.bond.units ∧
        q=i.cash.units-e.bond.units := by
  rw [firstAt,guarded,designation_iff]
  exact ⟨fun ⟨h,_,a⟩ => ⟨h,a⟩,fun ⟨h,a⟩ => ⟨h,h.2.2,a⟩⟩

theorem nameable (i v e) :
    (∃ m, chooseAt i v (.only m)=some (.target .appointed [e])) ↔
      Supported i ∧ e ∈ i.debts := by
  simp only [chooseAt,guarded]
  constructor
  · rintro ⟨m,h,w⟩
    exact ⟨h,((can_direct ..).mp ⟨m,w⟩).2⟩
  rintro ⟨h,w⟩
  obtain ⟨m,q⟩ := (can_direct (project i) v e).mpr ⟨h.2.2,w⟩
  exact ⟨m,h,q⟩

theorem silence (i e n q) :
    firstAt i .article .absent=some (.recorded .unsecured [⟨e,n⟩] q) ↔
      Supported i ∧ Lone i e ∧ n=min i.cash.units e.bond.units ∧
        q=i.cash.units-e.bond.units := by
  rw [firstAt,guarded,silence_iff]
  exact ⟨fun ⟨h,_,a⟩ => ⟨h,a⟩,fun ⟨h,a⟩ => ⟨h,h.2.2,a⟩⟩

theorem several (i) :
    chooseAt i .article .absent=some (.stop .partialTie) ↔
      Supported i ∧ 1 < (front i.debts).length := by
  rw [chooseAt,guarded,tie_iff]
  exact ⟨fun ⟨h,_,a⟩ => ⟨h,a⟩,fun ⟨h,a⟩ => ⟨h,h.2.2,a⟩⟩

theorem post_iff (i v s o) :
    postAt i v s=some o ↔ Supported i ∧
      (∃ z, Decision i v s z ∧ PathOf (policy v i) usual i.debts.length i.cash i.debts z o.book) ∧
      Split i.balance.due (covered i) (onAnchor i o.book) o.rest := by
  rw [postAt,guarded,posted_iff]
  exact ⟨fun ⟨h,_,a⟩ => ⟨h,a⟩,fun ⟨h,a⟩ => ⟨h,h.2.2,a⟩⟩

theorem agrees {i} (ok : Facts i) (v s) : postAt i v s=post i v s := by
  have h := preserved ok
  rw [postAt,if_pos ((supported ..).mpr h),post,post,
    if_pos ((check_iff ..).mpr h.2.2),if_pos ((check_iff ..).mpr ok)]
  rfl

theorem conservation {i v s o} (h : postAt i v s=some o) :
    spent o.book.rows + o.book.held = i.cash.units ∧
    From i.debts (o.book.rows.map Share.entry) ∧
    (∀ e ∈ i.debts, credited o.book.rows e.bond.key ≤ e.bond.units) ∧
    (o.rest.secured = covered i ↔ onAnchor i o.book ≤ i.balance.due - covered i) := by
  obtain ⟨_,p⟩ := (guarded i (post (project i) v s) o).mp h
  obtain ⟨a,b,c⟩ := balance p
  have q := untouched_iff p
  exact ⟨a,b,c,q⟩
end Dogma.Personal.Cash.PartialDestination.Dates
