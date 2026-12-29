import Dogma.BankRecognition



set_option autoImplicit false
namespace Dogma.Venue.Bank.Path
open Maintenance.Periods (Point Wire visible chosenTime)

def paired (x y : Item Row) : Wire :=
  ⟨x.what.entry,x.time,y.time,y.what.entry.toAccount⟩

theorem sequence (b xs z) (h : Chain b xs z) (o : Trace.Admissible xs) (x y)
    (ok : z = .customer x y) : x.uid≠y.uid ∧ x.time.earlier y.time=true := by
  induction h with
  | empty | bank => cases ok
  | client r s _ _ =>
    cases ok
    cases o with
    | cons _ _ _ sep =>
      obtain ⟨u,t⟩ := sep y (by simp)
      exact ⟨u,(Moment.before_iff ..).mpr t⟩
  | via _ _ _ _ _ ih =>
    cases o with
    | cons _ _ tail _ => exact ih tail ok

theorem statement (f t x y) (h : inspect f t=some (.customer x y)) (u v) :
    visible v f.c f.order.what.destination (paired x y) u =
      some (if (chosenTime v (paired x y)).through u then f.order.what.amount else 0) := by
  obtain ⟨j,p⟩ := (ledger ..).mp h
  obtain ⟨_,_,_,born,_,_,_,m,_,_,o,all⟩ := (valid ..).mp j
  obtain ⟨mem,c⟩ := (recognized _ _ _ h x).mp rfl
  obtain ⟨_,k⟩ := (atClient _ _ _ p m.1.1 y).mp rfl
  obtain ⟨_,_,time,_,_,_,_,_,amt,_⟩ := all x mem
  have ord := (sequence _ _ _ p o x y rfl).2
  have atBirth : f.c.born.through x.time=true := by
    simp only [Moment.before_iff,Moment.through_iff] at time born ⊢
    omega
  have between : x.time.through y.time=true := by simp [Moment.through,ord]
  have toAccount : y.what.entry.toAccount=f.order.what.destination.clientAccount :=
    (beq_iff_eq ..).mp ((Bool.and_eq_true ..).mp k).2
  simp [visible,paired,c,atBirth,between,toAccount,amt]

theorem pairedCredit (f t x y) (h : inspect f t=some (.customer x y)) (v) :
    visible v f.c f.order.what.destination (paired x y) t =
      some (credit v (.customer x y)) := by
  obtain ⟨j,p⟩ := (ledger ..).mp h
  obtain ⟨_,_,_,_,_,_,_,m,_,_,_,all⟩ := (valid ..).mp j
  have g := ((recognized _ _ _ h x).mp rfl).1
  have k := ((atClient _ _ _ p m.1.1 y).mp rfl).1
  have a := (List.mem_filter.mp g).2
  have b := (List.mem_filter.mp k).2
  obtain ⟨_,_,_,_,_,_,_,_,amt,_⟩ := all x g
  obtain ⟨_,_,_,_,_,_,_,_,amt',_⟩ := all y k
  rw [statement _ _ _ _ h]
  cases v <;> simp [chosenTime,paired,a,b,credit,first,last,amt,amt']
end Dogma.Venue.Bank.Path
