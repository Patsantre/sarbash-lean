import Dogma.BackingKinds
set_option autoImplicit false
namespace Dogma.Backing
open Obligations.Security
abbrev Debt := Position Key Person
abbrev Paper := Instrument Key

def Current (i : Paper) (p : Debt) :=
  i.effective=true ∧ i.securedId=p.id ∧ (i.method=.penalty →
    (p.basis=.contract → i.penaltyAgreedForContract=true) ∧
    (p.basis=.restitution → i.penaltyAgreedForRestitution=true))
theorem current_iff (i : Paper) (p : Debt) :
    i.recognizes p.id p.basis=true ↔ Current i p := by
  cases b : p.basis <;> by_cases h : i.method=.penalty <;>
    simp [Instrument.recognizes,Current,b,h,and_assoc]

def budget (i : Paper) (p : Debt) :=
  i.principalLimit.elim p.balance (min p.balance)
def Amount (i : Paper) (p : Debt) (n : Nat) :=
  n ≤ p.balance ∧ (∀ c, i.principalLimit=some c → n ≤ c) ∧
  (n=p.balance ∨ i.principalLimit=some n)
theorem amount_iff (i : Paper) (p : Debt) (n : Nat) :
    budget i p=n ↔ Amount i p n := by
  cases u : i.principalLimit <;> simp [budget,Amount,u,Option.elim] <;> omega

theorem accessory (i : Paper) (p : Debt) (b : Basis) (n : Nat) :
    i.backing p=.accessory b n ↔ Current i p ∧ i.method≠.independentGuarantee ∧
       b=p.basis ∧ 0<n ∧ Amount i p n := by
  rw [← current_iff,← amount_iff]
  cases k : i.recognizes p.id p.basis <;> by_cases g : i.method=.independentGuarantee <;>
    simp [Instrument.backing,budget,k,g]
  change (if budget i p=0 then Obligations.Security.Backing.absent else
    .accessory p.basis (budget i p))=.accessory b n ↔ b=p.basis ∧ 0<n ∧ budget i p=n
  generalize budget i p=a
  cases a with
  | zero => simp;omega
  | succ j =>
    simp
    constructor
    · rintro ⟨x,y⟩; exact ⟨x.symm,by omega,y⟩
    · rintro ⟨x,_,y⟩; exact ⟨x.symm,y⟩

theorem independent (i : Paper) (p : Debt) :
    i.backing p=.independentTerms ↔ Current i p ∧ i.method=.independentGuarantee := by
  rw [← current_iff]
  cases k : i.recognizes p.id p.basis <;> by_cases g : i.method=.independentGuarantee <;>
    simp [Instrument.backing,k,g]
  split <;> simp

def earmarked : Method → Bool
  | .pledge | .retention | .surety | .securityPayment => true
  | _ => false
def available (i : Paper) (p : Debt) :=
  if earmarked i.method then match i.backing p with
    | .accessory _ n => min n p.due
    | _ => 0
  else 0

theorem canUse (i : Paper) (p : Debt) (n : Nat) (pos : 0<n) :
    n ≤ available i p ↔ Current i p ∧ earmarked i.method=true ∧ n ≤ p.due ∧
      ∀ c, i.principalLimit=some c → n ≤ c := by
  have le := p.withinBalance
  have limit : n ≤ budget i p ↔ n ≤ p.balance ∧ ∀ c, i.principalLimit=some c → n ≤ c := by
    cases e : i.principalLimit <;> simp [budget,e,Option.elim] <;> omega
  rw [←current_iff]
  cases e : earmarked i.method with
  | false => simp [available,e];omega
  | true =>
    have g : i.method≠.independentGuarantee := by intro eq;simp [eq,earmarked] at e
    cases h : i.recognizes p.id p.basis <;> simp [available,e,Instrument.backing,g,h]
    · omega
    change n ≤ (match (if budget i p=0 then Obligations.Security.Backing.absent
                        else .accessory p.basis (budget i p)) with
                   | .accessory _ a => min a p.due
                   | _ => 0) ↔ _
    by_cases z : budget i p=0
    · simp [z]
      constructor
      · intro hh;omega
      · rintro ⟨a,b⟩
        have lt := limit.mpr ⟨Nat.le_trans a le,b⟩
        omega
    · simp [z,Nat.le_min,limit]
      exact ⟨fun ⟨⟨_,b⟩,a⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨Nat.le_trans a le,b⟩,a⟩⟩

theorem cap (i : Paper) (p : Debt) :
    available i p ≤ p.due ∧ available i p ≤ p.balance := by
  have k := p.withinBalance
  unfold available
  cases i.backing p <;> simp
  split
  · exact ⟨Nat.min_le_right ..,Nat.le_trans (Nat.min_le_right ..) k⟩
  · simp

structure Request where
  r : Relation
  debt : Debt
  instrument : Paper

def same (q : Request) :=
  attaches q.r && q.instrument.method==q.r.method && q.debt.id==q.r.main.key &&
    q.debt.creditor==q.r.main.creditor && q.debt.debtor==q.r.main.debtor &&
    decide (q.debt.balance ≤ q.r.main.units)

def capacity (q : Request) :=
  if same q then some (available q.instrument q.debt) else none

theorem grant (q : Request) (n : Nat) :
    capacity q=some n ↔ Tied q.r ∧ q.instrument.method=q.r.method ∧
    q.debt.id=q.r.main.key ∧ q.debt.creditor=q.r.main.creditor ∧ q.debt.debtor=q.r.main.debtor ∧
    q.debt.balance ≤ q.r.main.units ∧ available q.instrument q.debt=n := by
  simp [capacity,same,attaches_iff,and_assoc]

end Dogma.Backing
