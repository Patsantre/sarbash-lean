import Dogma.AgencyAddress
set_option autoImplicit false
namespace Dogma.Agency.History
open Recipient

def closed (v : Reading) (f : File) (xs : List (Item Delivery)) :=
  Trace.ordered xs && xs.all (recognized v f)

def delivered (f : File) (xs : List (Item Delivery)) := xs.map (asCreditor f.bond)

theorem chronology (f xs) :
    Trace.ordered (delivered f xs)=Trace.ordered xs := by
  unfold delivered
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    apply Bool.eq_iff_iff.mpr
    simp [Trace.ordered,ih,List.all_eq_true,List.mem_map]
    intro _; rfl

def total (t : Moment) : List (Item Delivery) → Nat
  | [] => 0
  | x::xs => (if x.time.through t then x.what.units else 0)+total t xs

theorem each (v f xs) : closed v f xs=true ↔
    Trace.Admissible xs ∧ ∀ e∈xs,e.what.giver≠e.what.recipient ∧
      Qualifies f.bond (asCreditor f.bond e) ∧ Protected v f e := by
  simp [closed,Trace.ordered_iff,List.all_eq_true,recognized_iff]

theorem credited (v f xs t) (ok : closed v f xs=true) :
    volume f.bond t (delivered f xs)=total t xs ∧
    ∀ e∈xs,routed v f e [] t=some
      (settle f.bond.units (if e.time.through t then e.what.units else 0)) := by
  have u := ((each ..).mp ok).2
  constructor
  · clear ok
    unfold delivered
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have h := (direct_iff ..).mpr (u x (by simp)).2.1
      have g := ih (fun y m => u y (List.mem_cons_of_mem _ m))
      simp only [List.map,volume,total,h,g,and_true]
      rfl
  · exact fun e m => routedPayment v f e t ((recognized_iff ..).mpr (u e m))

theorem allTimes (v f xs) (h : closed v f xs=true) :
    Trace.Admissible (delivered f xs) ∧
    ∀ t,volume f.bond t (delivered f xs)=total t xs := by
  exact ⟨(Trace.ordered_iff ..).mp (by rw [chronology];exact ((Bool.and_eq_true ..).mp h).1),
    fun t => (credited v f xs t h).1⟩

end Dogma.Agency.History
