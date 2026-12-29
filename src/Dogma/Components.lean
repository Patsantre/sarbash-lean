import Dogma.TransferExtent




set_option autoImplicit false
namespace Dogma.Components
open Replacement

structure Parts where
  costs : Nat
  charge : Nat
  capital : Nat
  late : Nat
  deriving DecidableEq, Repr

def Parts.total (s : Parts) := s.costs + s.charge + s.capital + s.late

def distribute (s : Parts) (p : Nat) : Parts :=
  let x := min p s.costs
  let y := min (p-x) s.charge
  let z := min (p-x-y) s.capital
  ⟨x,y,z,min (p-x-y-z) s.late⟩

def Ranked (s : Parts) (p : Nat) (r : Parts) :=
  r.costs ≤ s.costs ∧ r.charge ≤ s.charge ∧ r.capital ≤ s.capital ∧ r.late ≤ s.late ∧
  r.total = min p s.total ∧
  (0 < r.charge + r.capital + r.late → r.costs = s.costs) ∧
  (0 < r.capital + r.late → r.charge = s.charge) ∧
  (0 < r.late → r.capital = s.capital)

theorem ranked_iff (s : Parts) (p : Nat) (r : Parts) :
    distribute s p = r ↔ Ranked s p r := by
  cases r
  simp only [Ranked,Parts.total,distribute,Parts.mk.injEq]
  omega

theorem body (s : Parts) (p : Nat) :
    (distribute s p).capital = min (p-s.costs-s.charge) s.capital := by
  simp only [distribute]
  omega

theorem totals (s : Parts) (p : Nat) :
    (distribute s p).total + (p-s.total) = p := by
  have h := ((ranked_iff _ _ _).mp (rfl : distribute s p = _)).2.2.2.2.1
  omega

def limits : Parts := ⟨10,5,35,4⟩
def exampleFacts (p b : Nat) : Facts :=
  let n := (distribute limits p).capital
  let f := initiativePayment n
  {f with
   t := {f.t with frame := {f.t.frame with principal:={f.bond with units:=35}}},
   gift:=if b == 1 then some ⟨30,10,7,true,true⟩ else none,
   own:=if b == 2 && decide (0 < n) then some ⟨Actor.buyer,n,8⟩ else none,
   independentInterest:=(b == 0)}

def moved (p b : Nat) :=
  match solution .explanation (exampleFacts p b) with
  | .entitled n => n
  | _ => 0

theorem principal (p : Nat) :
    (distribute limits p).capital = min (p-15) 35 := by
  rw [body]
  change min (p-10-5) 35 = _
  omega

theorem edges :
    moved 10 0 = 0 ∧ moved 14 0 = 0 ∧ moved 15 0 = 0 ∧ moved 16 0 = 1 ∧
    moved 25 0 = 10 ∧ moved 25 1 = 0 ∧ moved 25 2 = 0 ∧
    moved 49 0 = 34 ∧ moved 50 0 = 35 ∧ moved 51 0 = 35 ∧
    moved 54 0 = 35 ∧ moved 55 0 = 35 ∧ moved 60 0 = 35 ∧
    distribute limits 60 = ⟨10,5,35,4⟩ ∧
    solution .explanation (exampleFacts 15 0) = .noPerformance ∧
    solution .explanation (exampleFacts 25 1) = .noTransfer ∧
    solution .explanation (exampleFacts 25 2) = .noTransfer := by decide

end Dogma.Components
