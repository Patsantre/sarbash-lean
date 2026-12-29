import Dogma.AssumedAccessory


set_option autoImplicit false
namespace Dogma.Assumption.Protection.Backup
open Obligations.DebtAssumption
open Life.Surety

structure Answer where
  previous : Option Bool
  incoming : Option Bool


  maximum : Option Nat
  deriving DecidableEq

def amount (a b : Option Bool) (limit : Nat) :=
  if a=some true ∨ b=some true then some limit
  else if (a=some false ∧ b=some false) ∨ limit=0 then some 0 else none

def prior (v : OldReading) (old : Bool) (yes : Option Bool) :=
  if old then if v=.byPerson then some true else yes else some false

def result (v : OldReading) (q : Point) (yes : Option Bool) : Answer :=
  let a := prior v q.old yes
  ⟨a,yes,amount a yes q.limit⟩

theorem prev (v q y) :
    ((result v q y).previous=some true ↔ q.old=true ∧ (v=.byPerson ∨ y=some true)) ∧
    ((result v q y).previous=none ↔ q.old=true ∧ v=.whole ∧ y=none) := by
  cases v <;> cases a : q.old <;> simp [result,prior,a]

theorem sameLimit (v q y) (n : Nat) (pos : 0<n) :
    (result v q y).maximum=some n ↔ q.limit=n ∧
       (q.old=true ∧ v=.byPerson ∨ y=some true) := by
  by_cases z : q.limit=0 <;> cases v <;> cases a : q.old <;> cases y with
  | none => simp [result,prior,amount,a,z,Nat.ne_of_lt pos]
  | some b => cases b <;> simp [result,prior,amount,a,z,Nat.ne_of_lt pos]

theorem possible (v q y) :
    (result v q y).maximum=none ↔ q.limit≠0 ∧ y=none ∧ (q.old=false ∨ v=.whole) := by
  by_cases z : q.limit=0 <;> cases v <;> cases a : q.old <;> cases y with
  | none => simp [result,prior,amount,a,z]
  | some b => cases b <;> simp [result,prior,amount,a,z]

theorem empty (v) (q : Point) (y) (h : q.limit=0) :
    (result v q y).maximum=some 0 := by
  cases v <;> cases a : q.old <;> cases y with
  | none => simp [result,prior,amount,h,a]
  | some b => cases b <;> simp [result,prior,amount,h,a]

theorem oldView (v q b) :
    ((result v q (some b)).previous,(result v q (some b)).incoming)=covers v q.old b := by
  cases v <;> cases h : q.old <;> cases b <;> simp [result,prior,h] <;> rfl

theorem different (q y) :
    result .byPerson q y≠result .whole q y ↔ q.old=true ∧ y≠some true := by
  cases h : q.old <;> cases y with
  | none => simp [result,prior,h]
  | some b => cases b <;> simp [result,prior,h]

theorem maximum (x q v y n) (a : point x=some q)
    (h : (result v q y).maximum=some n) :
    n≤q.balance ∧ (∀ k,x.security.instrument.principalLimit=some k → n≤k) := by
  by_cases h0 : n=0
  · simp [h0]
  have g := ((sameLimit _ _ _ n (Nat.pos_of_ne_zero h0)).mp h).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,b⟩ := (extract ..).mp a
  rw [←g,b]
  exact ⟨(balance ..).1,(balance ..).2.1⟩

theorem continuity (x p) (q : point x=some p) :
    p.old=true → p.owes=true := by
  obtain ⟨_,d,a,_,_,_,_,_,_,h,o,_⟩ := (extract ..).mp q
  intro k
  rw [k] at h
  exact o.trans ((refusal ..).1.mp h).1
end Dogma.Assumption.Protection.Backup
