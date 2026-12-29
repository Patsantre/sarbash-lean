import Dogma.SuretyInvoice
import Dogma.BackingSchedule



set_option autoImplicit false
namespace Dogma.Personal.Volume.Bill
open Obligations.Surety (Component)
structure Findings where
  creditDue : Bool
  credit : Nat
  law : Evidence
  pact : Evidence
  penalty : Nat
  caused : Bool
  harm : Nat
  costs : Nat
  deriving DecidableEq, Repr

def variants : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
def sources (f : Findings) :=
  variants.filter fun u => f.law.allows u.1 && f.pact.allows u.2

theorem supported (f : Findings) (l p : Bool) : (l,p) ∈ sources f ↔
    f.law.allows l=true ∧ f.pact.allows p=true := by
  have k : (l,p) ∈ variants := by cases l <;> cases p <;> decide
  simp only [sources,List.mem_filter,k,true_and,Bool.and_eq_true]

def toClaim (n : Nat) (f : Findings) (basis : Bool) : Claim :=
  ⟨n,if f.creditDue then f.credit else 0,if basis then f.penalty else 0,
    if f.caused then f.harm else 0,f.costs⟩


structure Award where
  price : Nat
  interest : Nat
  fine : Nat
  rest : Nat
  costs : Nat
  deriving DecidableEq, Repr

def granted (x : Claim) : Award :=
  ⟨x.price,x.interest,x.clause,x.provenLoss-x.clause,x.suitCosts⟩
def gross (x : Award) := x.price+x.interest+x.fine+x.rest+x.costs
theorem itemized (n f b x) : granted (toClaim n f b)=x ↔
    x.price=n ∧ x.interest=(if f.creditDue then f.credit else 0) ∧
    x.fine=(if b then f.penalty else 0) ∧
    x.rest=(if f.caused then f.harm else 0)-x.fine ∧ x.costs=f.costs := by
  cases x
  simp only [granted,toClaim,Award.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩;simp
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩;simp

def charge (i : Instrument) (spent : Nat) (x : Claim) :=
  let n := value x i.covers
  min n ((i.totalPaymentLimit.map (·-spent)).getD n)

theorem size (i s x) :
    charge i s x ≤ gross (granted x) ∧
    (i.covers=all → i.totalPaymentLimit=none → charge i s x=gross (granted x)) ∧
    (∀ n, i.totalPaymentLimit=some n → charge i s x ≤ n-s) := by
  have h : gross (granted x)=value x all := rfl
  rw [h]
  exact ⟨Nat.le_trans (Nat.min_le_left ..) (boundary ..),
    fun a k => by simp [charge,a,k],
    fun n k => by simp only [charge,k,Option.map,Option.getD];exact Nat.min_le_right ..⟩

structure Conclusion where
  law : Bool
  pact : Bool
  award : Award
  recoverable : Nat
  deriving DecidableEq, Repr
def possible (i : Instrument) (spent n : Nat) (f : Findings) :=
  (sources f).map fun u =>
    let x := toClaim n f (u.1 || u.2)
    Conclusion.mk u.1 u.2 (granted x) (charge i spent x)

theorem bill (i s n f l p x r) : Conclusion.mk l p x r ∈ possible i s n f ↔
    f.law.allows l=true ∧ f.pact.allows p=true ∧
      granted (toClaim n f (l || p))=x ∧ charge i s (toClaim n f (l || p))=r := by
  simp only [possible,List.mem_map,Conclusion.mk.injEq]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl,rfl,hx,hr⟩
    exact ⟨((supported ..).mp h).1,((supported ..).mp h).2,hx,hr⟩
  rintro ⟨a,b,h⟩;exact ⟨(l,p),(supported ..).mpr ⟨a,b⟩,rfl,rfl,h⟩

end Dogma.Personal.Volume.Bill
