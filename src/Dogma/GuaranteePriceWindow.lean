import Dogma.GuaranteeAccordFile



set_option autoImplicit false
namespace Dogma.Guarantee.Settlement.Static

def closed : Price → Bool
  | .fixed _ => true
  | .observed _ | .fromDay .. => false
  | .add a b | .subtract a b => closed a && closed b
  | .atMost _ a => closed a

def plain (q : Price) := amount (fun _ => 0) 0 q

theorem constant {q : Price} (h : closed q=true) (f : Input) (d : Nat) :
    amount f d q=plain q := by
  unfold plain
  induction q <;> simp_all [closed,amount]

def admits (q : Price) (n : Nat) :=
  closed (simplify q) && decide (plain (simplify q)=n)
def Bound (q : Price) (n : Nat) :=
  closed (simplify q)=true ∧ ∀ f d, amount f d q=n

theorem bound_iff (q n) : admits q n=true ↔ Bound q n := by
  simp only [admits,Bound,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,fun f d => (preserve f d q).symm.trans ((constant a f d).trans b)⟩
  · rintro ⟨a,b⟩
    exact ⟨a,(preserve _ _ _).trans (b _ _)⟩

theorem literal (n k) : admits (.fixed k) n=decide (k=n) := rfl
theorem unique {q m n} (x : Bound q m) (y : Bound q n) : m=n :=
  (x.2 (fun _ => 0) 0).symm.trans (y.2 _ _)
end Dogma.Guarantee.Settlement.Static

namespace Dogma.Guarantee.Register.Static
open Guarantee.Call Guarantee.Ledger
def checked (g : Undertaking) (p : Rule) (cap : Nat) (cut : Moment) (xs : History) (fs : Docket) :=
  Settlement.Static.admits g.quantity cap &&
    keys fs && fs.all (regular g p cap cut xs) && decide (total (allowed g cut) xs ≤ cap) &&
    xs.all (fun e => !allowed g cut e || fs.any (fun f => opened f e))

def Supported (g : Undertaking) (p : Rule) (cap : Nat) (cut : Moment) (xs : History) (fs : Docket) :=
  Settlement.Static.Bound g.quantity cap ∧ Separate fs ∧
    (∀ f ∈ fs, Proper g p cap cut xs f) ∧ total (allowed g cut) xs ≤ cap ∧
    ∀ e ∈ xs, allowed g cut e=true → ∃ f ∈ fs, opened f e=true

theorem coverage (g p n t xs fs) : checked g p n t xs fs=true ↔ Supported g p n t xs fs := by
  have h (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> simp
  simp only [checked,Supported,Bool.and_eq_true,Settlement.Static.bound_iff,keys_iff,decide_eq_true_eq,
    List.all_eq_true,regular_iff,h,List.any_eq_true,and_assoc]

theorem agrees {g : Undertaking} {k} (h : g.quantity=.fixed k) (p n t xs fs) :
    checked g p n t xs fs=justified g p n t xs fs := by
  have u : decide (g.quantity=Obligations.IndependentGuarantee.Quantity.fixed n)=decide (k=n) := by
    simp [h]
  unfold checked justified
  rw [u,h,Settlement.Static.literal]
end Dogma.Guarantee.Register.Static
