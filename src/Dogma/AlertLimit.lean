import Dogma.AlertDemand
import Dogma.EstateTrials
set_option autoImplicit false
namespace Dogma.Personal.Alert.VolumeCheck
open Transfer Transfer.Collateral Transfer.Inheritance Against



inductive Meaning where | nominal | secured deriving Repr, DecidableEq
def required (v : Meaning) (b : Case) :=
  match v with
  | .nominal => simple b
  | .secured => cap b



def asNominal (b : Case) (f : File) :=
  {f with p:={f.p with obligation:={f.p.obligation with bound:=simple b}}}

structure Reply where
  nominal : Nat
  secured : Nat
  passed : Nat
  barred : Bool
  deriving DecidableEq, Repr

def review (v : Meaning) (b : Case) (f : File) (w : Basis) (d : Defect) (c : Bond) :=
  if f.p.obligation.bound = required v b ∧ f.p.amount ≤ required v b then
    (titleOf b).bind fun z =>
      if c=z.successor then
        (Demand.consider w (asNominal b f) d b.payment b.claim b.paid b.reading b.clauses c b.cut).map
          (fun barred => Reply.mk (simple b) (cap b) c.units barred)
      else none
  else none

theorem assessed (v b f w d c r) :
    review v b f w d c=some r ↔
      f.p.obligation.bound=required v b ∧ f.p.amount≤required v b ∧
      ∃ z, titleOf b=some z ∧ c=z.successor ∧
      ∃ x, Demand.consider w (asNominal b f) d b.payment b.claim b.paid b.reading b.clauses c b.cut=some x ∧
        r=⟨simple b,cap b,c.units,x⟩ := by
  have guard (p : Prop) [Decidable p] (z : Option Reply) :
      (if p then z else none)=some r ↔ p ∧ z=some r := by
    split <;> simp_all
  unfold review
  rw [guard,Option.bind_eq_some]
  simp only [guard,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  cases Demand.consider w (asNominal b f) d b.payment b.claim b.paid b.reading b.clauses c b.cut <;>
    simp [eq_comm]

theorem limit (v b f w d c r) (h : review v b f w d c=some r) :
    c.units=r.passed ∧ r.passed≤r.secured ∧ r.secured≤r.nominal ∧
    (v=.secured → f.p.amount≤r.secured) := by
  obtain ⟨_,u,z,g,rfl,_,_,rfl⟩ := (assessed ..).mp h
  have p := bounds _ _ g
  exact ⟨rfl,p.2.2.1,p.2.2.2.1,fun hv => by simpa [hv,required] using u⟩

theorem same (v b f w d c) (h : simple b = cap b) :
    review v b f w d c = review .nominal b f w d c := by
  cases v <;> simp [review,required,h]

namespace Trials
def file (n m : Nat) : File :=
  {book with p:={book.p with obligation:={book.p.obligation with
    debt:=Inheritance.Trial.thin.payment.primary.b,bound:=n},amount:=m}}
def ask (n m : Nat) :=
  let b := Inheritance.Trial.thin
  Demand.consider .claim (file n m) lack b.payment b.claim b.paid b.reading b.clauses
    {called with units:=1} b.cut

def test (v : Meaning) (n m k : Nat) :=
  review v Inheritance.Trial.thin (file n m) .claim lack {called with units:=k}
set_option maxHeartbeats 5400000
set_option maxRecDepth 20000
theorem scope :
    ask 2 1=some true ∧ ask 1 1=none ∧
    test .nominal 2 1 1=some ⟨2,1,1,true⟩ ∧ test .secured 1 1 1=some ⟨2,1,1,true⟩ ∧
    test .secured 2 1 1=none ∧ test .nominal 1 1 1=none ∧
    test .secured 1 2 1=none ∧ test .nominal 2 2 2=none ∧
    review .secured Inheritance.Trial.thin {file 1 1 with agreement:=true} .claim lack
      {called with units:=1}=some ⟨2,1,1,false⟩ := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Personal.Alert.VolumeCheck
