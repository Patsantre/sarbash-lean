import Dogma.MoneyChain
import Dogma.SubstituteCases



set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
namespace Dogma.MoneyChain
open Destination Components

structure Both where
  ticket : Key
  a : Key
  x : Nat
  b : Key
  y : Nat
  deriving Repr, DecidableEq

def full (p : Payment) (t : Currency.Table) (r : Nat) (e : Both) : Option Nat := do
  let a ← invoice p t r 7
  let b ← invoice p t r 8
  if p.whenPaid.day == 40 && sameKind p [a.debt,b.debt] &&
    e.ticket == p.id && e.a == a.debt.bond.key && e.b == b.debt.bond.key &&
    e.x == a.debt.bond.units && e.y == b.debt.bond.units &&
    decide (e.x+e.y ≤ p.units)
  then some (p.units - (e.x+e.y)) else none

def PaidBoth (p : Payment) (t : Currency.Table) (r : Nat) (e : Both) (rest : Nat) :=
  ∃ a b, Invoice p t r 7 a ∧ Invoice p t r 8 b ∧ p.whenPaid.day = 40 ∧
    Pool p [a.debt,b.debt] ∧ e.ticket = p.id ∧ e.a = a.debt.bond.key ∧
    e.b = b.debt.bond.key ∧ e.x = a.debt.bond.units ∧ e.y = b.debt.bond.units ∧
    e.x + e.y + rest = p.units

theorem full_iff (p : Payment) (t : Currency.Table) (r : Nat) (e : Both) (rest : Nat) :
    full p t r e = some rest ↔ PaidBoth p t r e rest := by
  simp only [full,PaidBoth,bind,Option.bind_eq_some,← invoice_iff]
  constructor
  · rintro ⟨a,i,b,j,h⟩
    split at h
    · next g =>
      simp only [Bool.and_eq_true,pool_iff,beq_iff_eq,decide_eq_true_eq,and_assoc] at g
      obtain ⟨u,v,w,k,l,x,y,il⟩ := g
      cases h
      exact ⟨a,b,i,j,u,v,w,k,l,x,y,by omega⟩
    · cases h
  · rintro ⟨a,b,i,j,u,v,w,k,l,x,y,z⟩
    refine ⟨a,i,b,j,?_⟩
    split
    · congr 1; omega
    · next g =>
      simp only [Bool.and_eq_true,pool_iff,beq_iff_eq,decide_eq_true_eq,and_assoc] at g
      exact False.elim (g ⟨u,v,w,k,l,x,y,by omega⟩)

theorem outside (p : Payment) (t : Currency.Table) (r : Nat) (e : Both) (rest : Nat)
    (h : full p t r e = some rest) :
    ∃ a b, invoice p t r 7 = some a ∧ invoice p t r 8 = some b ∧
      enoughToAsk p [a.debt,b.debt] = false ∧ e.x + e.y + rest = p.units := by
  obtain ⟨a,b,i,j,_,_,_,_,_,x,y,z⟩ := (full_iff p t r e rest).mp h
  refine ⟨a,b,(invoice_iff _ _ _ _ _).mpr i,(invoice_iff _ _ _ _ _).mpr j,?_,z⟩
  apply Bool.eq_false_iff.mpr
  intro g
  have n := ((applies_iff _ _).mp g).2.2
  simp [Destination.principal] at n
  omega

def rate : Currency.Table := fun f =>
  if f == ⟨Currency.x,.official,40⟩ then some ⟨7,1⟩ else none
def view (p : Payment) (s : Signal) (r := 2) :=
  (statement p rate r s).map fun (o,x,y) =>
    (x.total,y.total,x.capital,y.capital,x.total+y.total,o.held)

theorem crossed :
    invoice (paid 50) rate 2 7 = some (post (paid 50) 7 70 20) ∧
    invoice (paid 50) rate 2 8 = some (post (paid 50) 8 70 20) ∧
    view (paid 50) (named 7) = some (50,100,50,70,150,0) ∧
    view (paid 50) (named 8) = some (100,50,70,50,150,0) ∧
    view (paid 50) (named 8) 1 = some (90,40,70,40,130,0) ∧
    view (paid 50) .absent = some (75,75,70,70,150,0) ∧
    view (paid 50) .unknown = none ∧
    view (paid 50) (named 9) = some (75,75,70,70,150,0) ∧
    view {paid 50 with payer:=3} (named 7) = none ∧
    view {paid 50 with payee:=3} (named 7) = none ∧
    view (paid 50 (.money 2)) (named 7) = none ∧
    statement (paid 50) (fun _ => none) 2 (named 7) = none := by
  repeat' first | apply And.intro | rfl

def both : Both := ⟨22,7,100,8,100⟩
def bothDebts := [debt 7 100 1 (some 40),debt 8 100 1 (some 40)]

theorem edge :
    view (paid 100) (named 8) = some (100,0,70,0,100,0) ∧
    amounts (report {} (paid 101) bothDebts (named 8) usual) = (0,100,0,1,some .carry) ∧
    amounts (report {} (paid 199) bothDebts .absent usual) = (0,0,0,199,some .fraction) ∧
    amounts (report {recycle:=true} (paid 199) bothDebts (named 7) usual) = (100,99,0,0,none) ∧
    view (paid 198) .absent = some (1,1,1,1,2,0) ∧
    view (paid 200) .absent = none ∧
    full (paid 199) rate 2 both = none ∧
    full (paid 200) rate 2 both = some 0 ∧
    full (paid 201) rate 2 both = some 1 ∧
    full (paid 200) rate 2 {both with b:=7} = none ∧
    full (paid 200) rate 2 {both with ticket:=23} = none ∧
    full (paid 200) rate 2 {both with y:=99} = none ∧
    full {paid 200 with payer:=3} rate 2 both = none := by
  repeat' first | apply And.intro | rfl

end Dogma.MoneyChain
