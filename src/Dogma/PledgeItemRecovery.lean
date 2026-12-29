import Dogma.PledgeItemSale
import Dogma.PledgeExpectation



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage.Assets
open Reliance (Expectation Addresses matchesInput address_iff Measure measured adjust range lifted)

structure Statement where
  paper : Expectation
  reasonable : Evidence
  deriving Repr, DecidableEq

def accepted (i : Input) (a : Statement) :=
  !i.facts.waived && a.reasonable==.yes && matchesInput i a.paper

def ProofOf (i : Input) (a : Statement) :=
  i.facts.waived=false ∧ a.reasonable=.yes ∧ Addresses i a.paper

theorem accepted_iff (i a) : accepted i a=true ↔ ProofOf i a := by
  simp [accepted,ProofOf,address_iff,and_assoc]

structure Position where
  pair : ResultLine
  relief : Nat
  left : Nat
  deriving Repr, DecidableEq

def read (d : End) (u : Bill) (w : From) (l : Lost.Reading) (i : Input) (v : Test)
    (a : Statement) (m : Measure) : List Position :=
  if accepted i a then
    (compare d u w l i v).map fun y =>
      let r := adjust m a.paper.amount y
      ⟨y,r,Inheritance.cap i.file-r⟩
  else []

theorem read_iff (d u w l i v a m z) : z ∈ read d u w l i v a m ↔
    ProofOf i a ∧ z.pair ∈ compare d u w l i v ∧
    z.relief=adjust m a.paper.amount z.pair ∧
    z.left=Inheritance.cap i.file-z.relief := by
  rw [read]
  cases b : accepted i a with
  | false => simp [←accepted_iff,b]
  | true =>
    cases z with
    | mk y n r =>
      simp only [if_true,List.mem_map,Position.mk.injEq,←accepted_iff,b,true_and]
      constructor
      · rintro ⟨p,h,rfl,rfl,rfl⟩
        exact ⟨h,rfl,rfl⟩
      · rintro ⟨h,rfl,rfl⟩
        exact ⟨y,h,rfl,rfl,rfl⟩

theorem atMost (d u w l i v y) (h : y ∈ compare d u w l i v) (m n) :
    adjust m n y ≤ n ∧ adjust m n y ≤ y.reduction ∧
    y.after.toNew + adjust m n y ≤ Inheritance.cap i.file ∧
    adjust m n y + (Inheritance.cap i.file-adjust m n y)=Inheritance.cap i.file := by
  obtain ⟨_,_,_,a,_⟩ := (compare_iff ..).mp h
  have b := limit _ _ _ _ _ _ _ h
  have r := range m n y.before.toNew y.after.toNew
  cases e : y.qualifies <;> simp only [adjust,e,Bool.false_eq_true,if_false,if_true] at a ⊢ <;> omega

theorem entire (d u w l i v y) (h : y ∈ compare d u w l i v) (m n) (big : y.before.toNew≤n) :
    adjust m n y=y.reduction ∧ Inheritance.cap i.file-adjust m n y=y.payable := by
  obtain ⟨_,_,_,a,_⟩ := (compare_iff ..).mp h
  have b := limit _ _ _ _ _ _ _ h
  have x : adjust m n y=y.reduction := by rw [a,adjust,lifted _ _ _ _ big]
  exact ⟨x,by omega⟩


theorem amounts (d u w l i v a m z) (h : z ∈ read d u w l i v a m) :
    z.relief≤a.paper.amount ∧ z.relief≤z.pair.reduction ∧
    z.relief+z.left=Inheritance.cap i.file ∧ z.pair.after.toNew≤z.left ∧
    (z.pair.before.toNew≤a.paper.amount → z.relief=z.pair.reduction) := by
  obtain ⟨_,q,t,b⟩ := (read_iff ..).mp h
  have k := atMost _ _ _ _ _ _ _ q m a.paper.amount
  have f := entire _ _ _ _ _ _ _ q m a.paper.amount
  omega

theorem interpretations (y : ResultLine) (n : Nat) :
    adjust .shortfall n y < adjust .damage n y ↔
      y.qualifies=true ∧ 0<n ∧ n<y.before.toNew ∧ 0<y.after.toNew ∧
        y.after.toNew<y.before.toNew := by
  cases e : y.qualifies <;> simp [adjust,e,Reliance.strict]

end Dogma.Personal.Transfer.Collateral.Damage.Assets
