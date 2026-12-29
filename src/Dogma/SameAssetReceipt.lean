import Dogma.SameAssetTests



set_option autoImplicit false
namespace Dogma.Reserve.SameAsset
open Refunds (Case History atTime counts)

def Linked (x : Case) (e : Item Steps.Credit) (xs : History) (t : Moment) : Prop :=
  ∀ r ∈ atTime xs t, e.uid ≠ r.uid ∧
    (counts x.file.pact r = true → e.time.earlier r.time = true)

def recorded (x : Case) (e : Item Steps.Credit) (xs : History) (t : Moment) (n : Need) :=
  if (atTime xs t).all (fun r => e.uid != r.uid &&
      (!counts x.file.pact r || e.time.earlier r.time)) then
    verified x e xs t n
  else none

theorem recorded_iff (x e xs t n y) :
    recorded x e xs t n = some y ↔ Linked x e xs t ∧ verified x e xs t n = some y := by
  have test (r : Item Refunds.Receipt) :
      (e.uid != r.uid && (!counts x.file.pact r || e.time.earlier r.time)) = true ↔
      e.uid ≠ r.uid ∧ (counts x.file.pact r = true → e.time.earlier r.time = true) := by
    cases p : counts x.file.pact r <;> simp [p]
  unfold recorded
  simp only [List.all_eq_true,test,Linked]
  split
  next h => exact ⟨fun a => ⟨h,a⟩,And.right⟩
  next h => exact ⟨by simp, fun ⟨a,_⟩ => False.elim (h a)⟩

theorem distinct_entry {x e xs t n y} (h : recorded x e xs t n = some y)
    (pos : 0 < y.obtained) :
    e.what.received = true ∧ e.what.recipient = n.creditor ∧ e.what.asset = n.asset ∧
    y.obtained + y.shortfall = x.file.due.amount ∧
    Trace.Admissible (atTime xs t) ∧ Linked x e xs t := by
  obtain ⟨u,v⟩ := (recorded_iff _ _ _ _ _ _).mp h
  obtain ⟨a,b,c,_,_,d⟩ := acquisition v pos
  obtain ⟨_,_,_,_,_,_,_,w⟩ := (verified_iff _ _ _ _ _ _).mp v
  exact ⟨a,b,c,d,w.1.2.1,u⟩

private theorem subset_cut (xs : History) {u t : Moment} (h : u.through t = true) :
    atTime (atTime xs t) u = atTime xs u := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    by_cases p : r.time.through u = true
    · have q : r.time.through t = true := by
        simp only [Moment.through_iff] at h p ⊢
        omega
      simp [atTime] at ih
      simp [atTime,p,q,ih]
    · simp [atTime] at ih
      cases q : r.time.through t <;> simp [atTime,p,q,ih]

theorem same_visible (x e xs ys t n y) (h : atTime xs t = atTime ys t) :
    recorded x e xs t n = some y ↔ recorded x e ys t n = some y := by
  have same (u : Moment) (hu : u.through t = true) :
      Refunds.received x xs u = Refunds.received x ys u := by
    unfold Refunds.received
    rw [← subset_cut xs hu,h,subset_cut ys hu]
  have members (r : Item Refunds.Receipt) (hr : r.time.through t = true) :
      r ∈ xs ↔ r ∈ ys := by
    have aux : r ∈ atTime xs t ↔ r ∈ atTime ys t := by rw [h]
    simpa only [atTime,List.mem_filter,hr,and_true] using aux
  have timely : Refunds.Timely x xs t ↔ Refunds.Timely x ys t := by
    constructor
    · intro a r hr ht hh
      rw [← same _ ht]
      exact a r ((members _ ht).mpr hr) ht hh
    · intro a r hr ht hh
      rw [same _ ht]
      exact a r ((members _ ht).mp hr) ht hh
  simp only [recorded_iff,Linked,verified_iff,Answer,Statement,timely,Refunds.received,h]

namespace Tests
def reused := {back stock with uid := incoming.uid}

theorem dual_id :
    verified four incoming [reused] past goal =
      some ⟨{oneBack with paid := 1,remaining := 0},0,4⟩ ∧
    recorded four incoming [reused] past goal = none ∧
    recorded four incoming [back stock] past goal =
      some ⟨{oneBack with paid := 1,remaining := 0},0,4⟩ ∧
    recorded four incoming [reused] at9 goal = some ⟨onHold,4,0⟩ := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Reserve.SameAsset
