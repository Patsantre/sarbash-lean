import Dogma.Shop



set_option autoImplicit false
namespace Dogma.Outstanding
structure Request where
  deal : Deal
  key : Key
  body : Demand
  deriving Repr, DecidableEq

def allowed (b : Bond) (es : List (Item Delivery)) :=
  b.debtor != b.creditor && b.conduct == .doAct && decide (0 < b.units) && Trace.ordered es

def check (b : Bond) (t : Moment) (es : List (Item Delivery)) (r : Request) : Option Bool :=
  if allowed b es then
    some (b.deal == r.deal && b.key == r.key && decide (0 < r.body.quantity) &&
      ({b with units := (balance b t es).openAmount} : Bond).matches r.body)
  else none

def Current (b : Bond) (t : Moment) (es : List (Item Delivery)) (r : Request) : Prop :=
  b.debtor ≠ b.creditor ∧ b.conduct = .doAct ∧ 0 < b.units ∧ Trace.Admissible es ∧
  b.deal = r.deal ∧ b.key = r.key ∧ 0 < r.body.quantity ∧
  b.creditor = r.body.byWhom ∧ b.debtor = r.body.against ∧
  b.conduct = r.body.conduct ∧ b.object = r.body.object ∧
  ∃ n, Received b t es n ∧ b.units = n + r.body.quantity

theorem current_iff (b : Bond) (t : Moment) (es : List (Item Delivery)) (r : Request) :
    check b t es r = some true ↔ Current b t es r := by
  unfold check
  split
  · next h =>
    simp [allowed,Trace.ordered_iff,and_assoc] at h
    simp only [Option.some.injEq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      Bond.matches,balance,settle,Current,← received_iff,and_assoc]
    constructor
    · rintro ⟨d,k,q,c,p,o,a,m⟩
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,d,k,q,c,p,o,a,_,rfl,by omega⟩
    · rintro ⟨_,_,_,_,d,k,q,c,p,o,a,n,rfl,m⟩
      exact ⟨d,k,q,c,p,o,a,by omega⟩
  · next h =>
    simp [allowed,Trace.ordered_iff,and_assoc] at h
    exact iff_of_false (by simp) (fun g => h g.1 g.2.1 g.2.2.1 g.2.2.2.1)

theorem ended (b : Bond) (es : List (Item Delivery)) (s t : Moment) (r : Request)
    (earlier : s.through t = true) (paid : b.units ≤ volume b s es) :
    check b t es r ≠ some true := by
  intro h
  obtain ⟨_,_,_,_,_,_,q,_,_,_,_,n,g,e⟩ := (current_iff _ _ _ _).mp h
  have := cut_monotone b es s t earlier
  have := (received_iff _ _ _ _).mpr g
  omega

open PerformanceExamples
def call (n : Nat) : Request := ⟨7,8,⟨10,20,.doAct,.money 1,n⟩⟩
def log := [transfer 10 3,{transfer 10 2 with uid := 3, time := ⟨3,2⟩}]
theorem payments :
    check price ⟨3,0⟩ log (call 5) = some true ∧
    check price ⟨3,1⟩ log (call 2) = some true ∧
    check price ⟨3,1⟩ log (call 5) = some false ∧
    check price ⟨3,1⟩ log {call 2 with key := 4} = some false ∧
    check price ⟨3,1⟩ log {call 2 with deal := 4} = some false ∧
    check price ⟨3,1⟩ [transfer 11 3] (call 5) = some true ∧
    check price ⟨3,1⟩ [transfer 10 3,transfer 10 3] (call 2) = none ∧
    check price ⟨3,2⟩ log (call 0) = some false ∧
    check price ⟨3,2⟩ log (call 5) = some false ∧ price.matches price.answer = true := by decide
open Shop
theorem future :
    investigate {test 2 with throughDay := 1} .yes .yes =
      some [.applies (restraint terms) .upcoming] ∧
    investigate {test 2 with throughDay := 1, openings := [opening 2 10 4 7,opening 2 10 4 7]}
      .yes .yes = none := by decide
end Dogma.Outstanding
