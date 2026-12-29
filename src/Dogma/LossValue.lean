import Dogma.LossResale


set_option autoImplicit false
namespace Dogma.Injury.Value
open Obligations.Damages (Trading)

inductive Kind where
  | destroyed | damage | spent | incurred | needed (necessary : Bool)
  deriving DecidableEq, Repr
structure Line where
  loss : Key
  known : Moment
  caused : Bool
  kind : Kind
  estimate : Nat
  deriving DecidableEq, Repr
def charge (l : Line) :=
  if l.caused && l.kind != Kind.needed false then l.estimate else 0
def total : List Line → Nat
  | [] => 0
  | l::ls => charge l+total ls
def cost (ls : List Line) (seen : Moment) :=
  if Many.distinct (ls.map Line.loss) && ls.all (fun l => l.known.through seen) then
    some (total ls)
  else none

inductive Count : List Line → Nat → Prop
  | empty : Count [] 0
  | accept {l : Line} {ls n} (h : Count ls n) (p : l.caused=true) (v : l.kind≠.needed false) :
      Count (l::ls) (l.estimate+n)
  | skip {l : Line} {ls n} (h : Count ls n) (p : l.caused=false ∨ l.kind=.needed false) :
      Count (l::ls) n
theorem counted (ls n) : Count ls n ↔ total ls=n := by
  constructor
  · intro h
    induction h with
    | empty => rfl
    | accept _ p v ih => simp [total,charge,p,v,ih]
    | skip _ p ih => rcases p with p|p <;> simp [total,charge,p,ih]
  rintro rfl
  induction ls with
  | nil => exact .empty
  | cons l ls ih =>
    by_cases p : l.caused=true ∧ l.kind≠.needed false
    · rw [total,show charge l=l.estimate by simp [charge,p.1,p.2]]
      exact .accept ih p.1 p.2
    have no : l.caused=false ∨ l.kind=.needed false := by
      by_cases h : l.caused=true
      · right; exact Classical.byContradiction (fun a => p ⟨h,a⟩)
      left; simpa using h
    rw [total,show charge l=0 by rcases no with a|a <;> simp [charge,a],Nat.zero_add]
    exact .skip ih no

theorem cost_iff (ls seen n) : cost ls seen=some n ↔
    Many.Distinct (ls.map Line.loss) ∧ (∀ l ∈ ls, l.known.through seen=true) ∧ Count ls n := by
  rw [cost,Defects.if_result]
  simp [Many.distinct_iff,List.all_eq_true,counted,and_assoc]
theorem same (l m : Line) (ls seen) (e : l.loss=m.loss) :
    cost (l::m::ls) seen=none := by
  simp [cost,Many.distinct,e]



def reaches (t : Trading) (n : Nat) :=
  t.expectedRevenue+t.actualCosts ≤ t.actualRevenue+t.expectedCosts+n
theorem exact (t n) :
    t.shortfall=n ↔ reaches t n ∧ ∀ k, reaches t k → n≤k := by
  unfold reaches Trading.shortfall
  constructor
  · intro h
    exact ⟨by omega,by intro k hk; omega⟩
  rintro ⟨h,least⟩
  have := least (t.expectedRevenue+t.actualCosts-(t.expectedCosts+t.actualRevenue)) (by omega)
  omega

inductive ProfitRule where
  | floor | substitute | feasible
  deriving DecidableEq, Repr
structure Income where
  machine : Key
  earned : Moment
  known : Moment
  fromDelay : Bool
  amount : Nat
  deriving DecidableEq, Repr

def gain (k : Key) (late back seen : Moment) (x : Income) :=
  if late.through x.earned && x.earned.earlier back && x.machine==k && x.fromDelay
    then if x.known.through seen && x.earned.through x.known then some x.amount else none
    else some 0
theorem counted_gain (k l b s x n) (p : n>0) :
    gain k l b s x=some n ↔ l.through x.earned=true ∧ x.earned.earlier b=true ∧
      x.machine=k ∧ x.fromDelay=true ∧ x.known.through s=true ∧
      x.earned.through x.known=true ∧ x.amount=n := by
  rw [gain]
  split <;> rename_i h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp [Defects.if_result,h.1.1.1,h.1.1.2,h.1.2,h.2,and_assoc]
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  simp [Ne.symm (Nat.ne_of_gt p)]
  intro a b c d
  exact False.elim (h ⟨⟨⟨a,b⟩,c⟩,d⟩)

def profit (v : ProfitRule) (t : Trading) (opportunity : Bool) (income : Nat) :=
  let own := if opportunity then t.shortfall else 0
  match v with
  | .floor => max own income
  | .substitute => if income>0 then income else own
  | .feasible => if opportunity then max own income else 0

theorem alternatives (t ok n) :
    profit .floor t ok n≠profit .feasible t ok n ↔ ok=false ∧ 0<n := by
  cases ok <;> simp [profit] <;> omega
theorem substitution (t ok n) :
    profit .floor t ok n≠profit .substitute t ok n ↔ ok=true ∧ 0<n ∧ n<t.shortfall := by
  cases ok <;> simp [profit] <;> split <;> omega

structure Award where
  actual : Nat
  expected : Nat
  restored : Nat
  owing : Nat
  deriving DecidableEq, Repr

def calculate (a p back paid : Nat) : Award :=
  ⟨a,p,min a back,(a-back+p)-paid⟩
theorem remaining (a p back paid k) : (calculate a p back paid).owing=k ↔
    (k=0 ∧ a+p≤min a back+paid) ∨ (k>0 ∧ k+min a back+paid=a+p) := by
  simp [calculate]
  omega
theorem full (a p back paid) :
    (calculate a p back paid).owing+min (a+p) (min a back+paid)=a+p := by
  simp [calculate]; omega

def decideLoss (l : Line) (profitId : Key) (seen : Moment) (v : ProfitRule)
    (t : Trading) (ok : Bool) (n back paid restoredId : Nat) : Option Award := do
  if l.loss==profitId || l.loss != restoredId then none else
    let a ← cost [l] seen
    return calculate a (profit v t ok n) back paid
theorem result (l i s v t ok n x y r z) : decideLoss l i s v t ok n x y r=some z ↔
    l.loss≠i ∧ l.loss=r ∧ l.known.through s=true ∧ calculate (charge l) (profit v t ok n) x y=z := by
  by_cases a : l.loss=i <;> by_cases b : l.loss=r <;> cases c : l.known.through s <;>
    simp [decideLoss,cost,Many.distinct,total,a,b,c]
  split <;> rename_i h <;> simp [h]
end Dogma.Injury.Value
