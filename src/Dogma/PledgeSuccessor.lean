import Dogma.EstatePrincipal
import Dogma.PledgeRejection
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current
open Denial Promise

open Inheritance.File


structure Status where
  title : Bond
  collectible : Nat
  beforeRefusal : Option Suit
  why : Option Effect
  deriving DecidableEq, Repr

def Status.claim (u : Status) :=
  if u.why.isSome then none else u.beforeRefusal

def assessment (i : Input) (p : Party) (bound : Nat) (v : Timing) (s : Size) (t : Moment) : Status :=
  ⟨(recipient i p).file.payment.primary.b,bound,
    demand .ordinary (current (Inheritance.before i.file i.data t) p),refusedAt i p v s t⟩

theorem effective (i p n v s t r) (ok : Ready i p t) :
    (assessment i p n v s t).claim=some r ↔
      refusedAt i p v s t=none ∧ Inheritance.Conditions i.file i.data t ∧
      0<Inheritance.cap i.file ∧
      r=⟨i.file.payment.i.creditor,i.file.payment.i.surety,i.file.payment.i.id,
       i.file.payment.primary.b.key,.money i.data.currency,Inheritance.cap i.file⟩ := by
  rw [←recourse i p t r ok.2.1 ok.2.2.1]
  cases h : refusedAt i p v s t <;> simp [Status.claim,assessment,h]

def heir (e : Data) : Party := ⟨e.accepted.heir,e.death.happened,e.accepted.date⟩

def passes (i : Input) (e : Data) (t : Moment) :=
  let b := i.file.payment.primary.b
  Ready i (heir e) t ∧ e.paid=[] ∧ b.conduct=.doAct ∧ b.object=.money i.data.currency ∧
    Principal.Basis (original i.file e) e.accepted t e.known ∧ e.accepted.heir≠b.creditor

def inheritance (i : Input) (e : Data) (v : Timing) (s : Size) (t : Moment) : Option Status := do
  if !(allowed i (heir e) t) then none
  else if !e.paid.isEmpty then none
  else if i.file.payment.primary.b.conduct ≠ .doAct ∨
      i.file.payment.primary.b.object ≠ .money i.data.currency then none
  else
    let (_,room,_) ← primary (original i.file e) e.accepted t e.known []
    some (assessment i (heir e) room v s t)

def available (i : Input) (e : Data) :=
  min i.file.payment.primary.b.units (e.accepted.value-e.accepted.consumed)

theorem heritage (i e v s t z) :
    inheritance i e v s t=some z ↔ passes i e t ∧
     z=assessment i (heir e) (available i e) v s t := by
  have eq : e.paid.isEmpty=true ↔ e.paid=[] := by cases e.paid <;> simp [List.isEmpty]
  have size : Principal.roomLeft (original i.file e) e.accepted t=available i e := by
    simp [Principal.roomLeft,Principal.unpaid,original,available,volume]
  simp only [inheritance,passes,←allowed_iff,←eq]
  split
  · rename_i h; simp at h; simp [h]
  split
  · rename_i h; simp at h; simp [h]
  split
  · rename_i h
    rcases h with h|h <;> simp [h]
  rename_i a b c
  simp at a b c
  rw [←size]
  simp only [a,b,c.1,c.2,true_and]
  cases h : primary (original i.file e) e.accepted t e.known [] with
  | none =>
    have bad : ¬(Principal.Basis (original i.file e) e.accepted t e.known ∧
          e.accepted.heir≠i.file.payment.primary.b.creditor) := by
      rintro ⟨x,y⟩
      have q := (Principal.atStart _ _ _ _ _).mpr ⟨x,y,rfl⟩
      rw [h] at q; contradiction
    simp [bind,Option.bind,←and_assoc,bad]
  | some r =>
    obtain ⟨x,y,rfl⟩ := (Principal.atStart ..).mp h
    exact (Option.some.injEq ..).to_iff.trans
      ⟨fun j => ⟨⟨x,y⟩,j.symm⟩,fun j => j.2.symm⟩
end Dogma.Personal.Transfer.Collateral.Damage.Current
