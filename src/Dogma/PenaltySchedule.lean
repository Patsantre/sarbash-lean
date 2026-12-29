import Dogma.PenaltyPeriodsCharge


set_option autoImplicit false
namespace Dogma.Forfeit.Period
structure Reading where
  clause : Condition
  rounding : Use
  choice : Choice
abbrev Row := Nat × Nat
def Detail (h : History) (r : Reading) (d n : Nat) :=
  Fits r.clause h r.choice d ∧ ∃ k, Charged r.rounding r.clause.calendar d k ∧ charge r.clause k=n
def fitsAll (h : History) (ws : List Reading) (rows : List Row) :=
  ws.any (fun r => rows.all fun e => assess r.rounding r.clause h r.choice e.1==some e.2)
theorem joint (h ws rows) : fitsAll h ws rows=true ↔
    ∃ r ∈ ws, ∀ e ∈ rows, Detail h r e.1 e.2 := by
  simp [fitsAll,List.any_eq_true,List.all_eq_true,Detail,formula]

def walk (h : History) (r : Reading) : List Nat → Option (List Row)
  | [] => some []
  | d::ds => do
    let n ← assess r.rounding r.clause h r.choice d
    let tail ← walk h r ds
    return (d,n)::tail
def declared (h : History) (r : Reading) : List Nat → List Row → Prop
  | [],[] => True
  | d::ds,e::rs => d=e.1 ∧ Detail h r d e.2 ∧ declared h r ds rs
  | _,_ => False
theorem sequence (h r ds rs) : walk h r ds=some rs ↔ declared h r ds rs := by
  induction ds generalizing rs with
  | nil => cases rs <;> simp [walk,declared]
  | cons d ds ih =>
    cases rs with
    | nil =>
      cases a : assess r.rounding r.clause h r.choice d <;> cases b : walk h r ds <;>
        simp [walk,declared,a,b]
    | cons e rs =>
      rcases e with ⟨u,v⟩
      have det : Detail h r d v ↔ assess r.rounding r.clause h r.choice d=some v :=
        (formula ..).symm
      simp only [declared,det,←ih]
      cases a : assess r.rounding r.clause h r.choice d <;> cases b : walk h r ds <;>
        simp [walk,a,b,and_assoc]
def outcomes (h : History) (ws : List Reading) (dates : List Nat) :=
  ws.bind fun r => (walk h r dates).toList
theorem exhaustive (h ws ds rs) : rs ∈ outcomes h ws ds ↔
    ∃ r ∈ ws, declared h r ds rs := by
  have q (l : Option (List Row)) : rs ∈ l.toList ↔ l=some rs := by
    cases l <;> simp [Option.toList,eq_comm]
  simp only [outcomes,Joint.collect,q,sequence]
theorem notLess (v x n m) (h : n≤m) :
    charge x (count v x.calendar n)≤charge x (count v x.calendar m) := by
  have k := Nat.mul_le_mul_right (x.base*x.title.chosen.tariff.dailyBps)
    (monotone v x.calendar _ _ h)
  cases p : x.title.chosen.tariff.totalCap <;> simp [charge,gross,p,Option.elim] <;> omega
theorem bound (x k t) (h : x.title.chosen.tariff.totalCap=some t) :
    charge x k≤t*10000 ∧
      (charge x k=t*10000 ↔ t*10000≤gross x k) := by
  simp [charge,h,Option.elim] <;> omega
end Dogma.Forfeit.Period
