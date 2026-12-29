import Dogma.MercyCondition
import Dogma.NoticeCut
set_option autoImplicit false
namespace Dogma.Mercy.Notice
open Forgiveness

structure Mailing where
  sent : Item Rejection
  delivered : Option Moment
  deriving DecidableEq, Repr

def responses (arrival : Bool) (xs : List Mailing) :=
  xs.filterMap fun m =>
    if arrival then m.delivered.map (fun t => {m.sent with time:=t}) else some m.sent

def report (f : File) (arrival : Bool) (xs : List Mailing) :=
  {f with mailed:=responses arrival xs}

theorem dispatched (b f xs s) :
    objects b (report f false xs) s=true ↔
      ∃ x ∈ xs, x.sent.time.through s=true ∧ replies b f x.sent=true ∧
      x.sent.time.through f.limit=true := by
  rw [objects_iff]
  have h : responses false xs=xs.map Mailing.sent := by
    induction xs with
    | nil => rfl
    | cons m ms ih => simp [responses,List.filterMap] at *; exact ih
  simp [Timely,report,h,List.mem_map,replies,and_assoc]
  constructor
  · rintro ⟨_,⟨x,m,rfl⟩,v⟩;exact ⟨x,m,v⟩
  · rintro ⟨x,m,v⟩;exact ⟨_,⟨x,m,rfl⟩,v⟩
end Dogma.Mercy.Notice
