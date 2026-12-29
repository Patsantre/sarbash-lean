import Dogma.DefaultTime
import Dogma.Advance
import Dogma.CompetingCreditors




set_option autoImplicit false
namespace Dogma.ExchangeTime
open DemandTime DefaultTime

inductive Basis where | explanation | independent
  deriving Repr, DecidableEq
inductive Reading where | isolated531 | with328
  deriving Repr, DecidableEq
inductive Change where | ordinary | excluded | waitUntilFull
  deriving Repr, DecidableEq
inductive Way where | stop | decline
  deriving Repr, DecidableEq

structure Exchange where
  principal : Bond
  advance : Case
  calls : List (Item Call)
  agreedLast : Option Nat
  reasonableLast : Nat
  conditional : Bool
  reciprocal : Bool
  obvious : Bool
  matched : Bool
  change : Change
  deriving Repr, DecidableEq

def joined (x : Exchange) :=
  x.conditional && x.principal.deal == x.advance.claim.deal &&
    x.principal.key != x.advance.claim.key &&
    x.principal.creditor == x.advance.claim.debtor &&
    x.principal.debtor == x.advance.claim.creditor

def Connected (x : Exchange) :=
  x.conditional = true ∧ x.principal.deal = x.advance.claim.deal ∧
    x.principal.key ≠ x.advance.claim.key ∧
    x.principal.creditor = x.advance.claim.debtor ∧ x.principal.debtor = x.advance.claim.creditor

theorem joined_iff (x : Exchange) : joined x = true ↔ Connected x := by
  simp [joined,Connected,and_assoc]

def period (x : Exchange) (d : Nat) :=
  if joined x then Advance.waiting x.advance.claim x.advance.cut x.advance.paid d else none

theorem period_iff (x : Exchange) (d : Nat) (w : Timing.Window) :
    period x d = some w ↔ Connected x ∧ 0 < d ∧
      ∃ e, Advance.Trigger x.advance.claim x.advance.cut x.advance.paid e ∧
        w.start = e.time.day + 1 ∧ w.last = e.time.day + d := by
  unfold period
  cases h : joined x <;> simp [← joined_iff,h,Advance.period_iff]

def due (u : Basis) (x : Exchange) :=
  match x.agreedLast with
  | some k => decide (k < x.advance.cut.day)
  | none => if u == Basis.explanation then decide (x.reasonableLast < x.advance.cut.day)
            else (deadlines x.advance.claim .presentation blank x.advance.cut x.calls).any
              (fun k => decide (k < x.advance.cut.day))

def Past (u : Basis) (x : Exchange) :=
  (∃ k, x.agreedLast = some k ∧ k < x.advance.cut.day) ∨
  (x.agreedLast = none ∧ ((u = .explanation ∧ x.reasonableLast < x.advance.cut.day) ∨
    (u = .independent ∧ ∃ m, Begun x.advance.claim .presentation blank x.advance.cut x.calls m ∧
      m.day + 7 < x.advance.cut.day)))

theorem due_iff (u : Basis) (x : Exchange) : due u x = true ↔ Past u x := by
  cases k : x.agreedLast with
  | some n => simp [Past,due,k]
  | none =>
    cases u with
    | explanation => simp [Past,due,k]
    | independent =>
      simp [Past,due,k,List.any_eq_true,deadlines_iff]
      constructor
      · rintro ⟨d,⟨m,g,rfl⟩,e⟩
        exact ⟨m,g,e⟩
      · rintro ⟨m,g,e⟩
        exact ⟨_,⟨m,g,rfl⟩,e⟩

def available (u : Basis) (x : Exchange) :=
  joined x && openDebt x.advance && (due u x || x.obvious)

def Precondition (u : Basis) (x : Exchange) :=
  Connected x ∧ Open x.advance ∧ (Past u x ∨ x.obvious = true)

theorem available_iff (u : Basis) (x : Exchange) :
    available u x = true ↔ Precondition u x := by
  simp [available,Precondition,joined_iff,open_iff,due_iff,and_assoc]

def received (x : Exchange) := volume x.advance.claim x.advance.cut x.advance.paid

def limit (v : Reading) (x : Exchange) (w : Way) :=
  if x.change == .excluded then 0
  else if v == .isolated531 then x.principal.units
  else if !x.reciprocal then 0
  else if x.change == .waitUntilFull && w == .stop then x.principal.units
  else if received x == 0 then x.principal.units
  else if x.matched && x.principal.units == x.advance.claim.units then
    x.principal.units - received x else 0

def Full (v : Reading) (x : Exchange) (w : Way) :=
  v = .isolated531 ∨ (x.reciprocal = true ∧
    ((x.change = .waitUntilFull ∧ w = .stop) ∨ received x = 0))

def InPart (v : Reading) (x : Exchange) (n : Nat) :=
  v = .with328 ∧ x.reciprocal = true ∧ x.matched = true ∧
    x.principal.units = x.advance.claim.units ∧ n + received x ≤ x.principal.units

theorem limit_iff (v : Reading) (x : Exchange) (w : Way) (n : Nat) (pos : 0 < n) :
    n ≤ limit v x w ↔ x.change ≠ .excluded ∧
      ((Full v x w ∧ n ≤ x.principal.units) ∨ InPart v x n) := by
  have small : n ≤ x.principal.units - received x ↔ n + received x ≤ x.principal.units := by omega
  have z : ¬n ≤ 0 := by omega
  simp only [limit,Full,InPart,beq_iff_eq,Bool.and_eq_true,Bool.not_eq_true]
  split
  · simp_all
  split
  · next h => simp_all
  next h =>
    cases v with
    | isolated531 => contradiction
    | with328 =>
      cases q : x.reciprocal
      · simp [z]
      · by_cases k : x.change = .waitUntilFull ∧ w = .stop
        · have e := k.1
          have f := k.2
          simp_all
          omega
        · by_cases l : received x = 0
          · simp_all
          · cases v1 : x.change <;> cases w <;> simp_all <;> split <;> simp_all <;> omega

def may (v : Reading) (u : Basis) (x : Exchange) (w : Way) (n : Nat) :=
  available u x && decide (0 < n) && decide (n ≤ limit v x w)

theorem may_iff (v : Reading) (u : Basis) (x : Exchange) (w : Way) (n : Nat) :
    may v u x w n = true ↔ Precondition u x ∧ 0 < n ∧ x.change ≠ .excluded ∧
      ((Full v x w ∧ n ≤ x.principal.units) ∨ InPart v x n) := by
  by_cases h : 0 < n
  · simp [may,available_iff,limit_iff _ _ _ _ h,h,and_assoc]
  · simp [may,h]

structure Action where
  how : Way
  size : Nat
  deriving Repr, DecidableEq

def remedies (v : Reading) (u : Basis) (x : Exchange) :=
  [Way.stop,Way.decline].bind fun w =>
    ((throughZero (limit v x w)).filter (may v u x w)).map (Action.mk w)

theorem remedies_iff (v : Reading) (u : Basis) (x : Exchange) (w : Way) (n : Nat) :
    ⟨w,n⟩ ∈ remedies v u x ↔ may v u x w n = true := by
  simp only [remedies,Joint.collect,List.mem_map,List.mem_filter,throughZero_iff,Action.mk.injEq]
  constructor
  · rintro ⟨a,_,z,⟨_,m⟩,rfl,rfl⟩
    exact m
  · intro h
    have k := h
    simp only [may,Bool.and_eq_true,decide_eq_true_eq] at k
    exact ⟨w,by cases w <;> simp,n,⟨k.2,h⟩,rfl,rfl⟩

end Dogma.ExchangeTime
