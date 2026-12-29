import Dogma.GuaranteeSoleTests
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
namespace Dogma.Guarantee.Personal



structure Lot where
  key : Key
  owner : Person
  excepted : Bool
  availableMoney : Nat
  deriving DecidableEq, Repr

def general (p : Person) (xs : List Lot) :=
  xs.filter fun a => a.owner==p && !a.excepted
theorem property (p xs a) :
    a ∈ general p xs ↔ a ∈ xs ∧ a.owner=p ∧ a.excepted=false := by
  simp [general,List.mem_filter,and_assoc]

def funds (xs : List Lot) :=
  xs.foldr (fun a n => a.availableMoney+n) 0
def fresh (xs : List Lot) := EventKeys.distinct (xs.map Lot.key)

structure Docket where
  text : Intake.Dispatch
  debt : Bond
  choice : Nomination
  request : Order
  data : Feed
  cut : Moment

def live (x : Docket) (n : Nat) :=
  issue x.choice x.text.text x.debt x.request && Intake.left x.text x.cut &&
    Intake.inspect (Intake.original x.text) (Intake.chronology x.text x.data x.cut) x.cut ==
      Intake.Result.nominal n && decide (0<n)

def pools (x : Docket) (n : Nat) (xs : List Lot) :=
  if live x n && fresh xs then
    some (general x.debt.debtor xs,general x.text.text.parties.guarantor xs)
  else none

theorem pools_iff (x n xs a b) :
    pools x n xs=some (a,b) ↔
    issue x.choice x.text.text x.debt x.request=true ∧ Intake.Left x.text x.cut ∧
    Intake.inspect (Intake.original x.text) (Intake.chronology x.text x.data x.cut) x.cut =
      Intake.Result.nominal n ∧ 0<n ∧ EventKeys.Unique (xs.map Lot.key) ∧
    general x.debt.debtor xs=a ∧ general x.text.text.parties.guarantor xs=b := by
  unfold pools
  split <;> simp_all [live,fresh,Intake.left_iff,EventKeys.distinct_iff,and_assoc]

theorem persons (x n xs a b) (h : pools x n xs=some (a,b)) :
    x.debt.creditor=x.text.text.parties.named ∧
    x.debt.debtor≠x.text.text.parties.guarantor ∧
    ∀ k ∈ a, k ∉ b := by
  obtain ⟨ok,_,_,_,_,rfl,rfl⟩ := (pools_iff ..).mp h
  obtain ⟨_,u,_,_,_,_,_,d,c,_⟩ := (links ..).mp ok
  have neq : x.debt.debtor≠x.text.text.parties.guarantor := d ▸ u
  exact ⟨c,neq,fun k w v => neq (((property ..).mp w).2.1.symm.trans ((property ..).mp v).2.1)⟩

def gap (x n xs) := (pools x n xs).map (fun p => n-funds p.2)
theorem ready (x n xs) :
    gap x n xs=some 0 ↔ ∃ a b, pools x n xs=some (a,b) ∧ n≤funds b := by
  cases h : pools x n xs with
  | none => simp [gap,h]
  | some p => cases p; simp [gap,h,Nat.sub_eq_zero_iff_le,and_assoc]


open Issuance.Sole.Example
def sample : Docket := ⟨dispatch,builder,.applicant,order,silent,now⟩
def home : Lot := ⟨1,2,false,1000⟩
def held : Lot := ⟨2,3,false,390⟩
def nextOne : Lot := ⟨3,3,false,10⟩
def sheltered := {nextOne with excepted:=true}
theorem test :
    gap sample 400 []=some 400 ∧ gap sample 400 [home,held]=some 10 ∧
    pools sample 400 [home,held,nextOne]=some ([home],[held,nextOne]) ∧
    gap sample 400 [home,held,nextOne]=some 0 ∧
    gap sample 400 [home,held,sheltered]=some 10 ∧
    gap sample 400 [home,held,held]=none ∧
    gap {sample with cut:=⟨2,0⟩} 400 [home,held]=none ∧
    gap {sample with request:={order with toWhom:=2}} 400 [home,held]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Personal
