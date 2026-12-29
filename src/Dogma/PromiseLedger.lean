import Dogma.PromiseScope
import Dogma.SuretyRoute



set_option autoImplicit false
namespace Dogma.Personal.Routes.Tape

structure Balance where
  debt : Position
  excessD : Nat
  excessP : Nat
  deriving DecidableEq, Repr

inductive Event where
  | main (amount : Nat)
  | guarantor (amount : Nat)
  | suit (principal extra : Nat)
  | borrowerPaid (amount : Nat)
  | suretyPaid (amount : Nat)
  deriving DecidableEq, Repr

def add (z : Balance) : Event → Option Balance
  | .main n => (post z.debt (.claimD n)).map fun d => {z with debt:=d}
  | .guarantor n => (post z.debt (.claimP n)).map fun d => {z with debt:=d}
  | .suit n k => (run z.debt [.claimD n,.claimP k]).map fun d => {z with debt:=d}
  | .borrowerPaid n =>
    let d := z.debt.face
    some ⟨⟨d-n,z.debt.free⟩,z.excessD+(n-d),z.excessP⟩
  | .suretyPaid n =>
    let m := min z.debt.face z.debt.free
    some ⟨⟨z.debt.face-min m n,z.debt.free-min m n⟩,z.excessD,z.excessP+(n-m)⟩

def At (z : Balance) (x : Event) (w : Balance) : Prop :=
  let a := z.debt.face
  let b := z.debt.free
  match x with
  | .main n => 0<n ∧ n≤a ∧ w=z
  | .guarantor n => 0<n ∧ n≤a ∧ n≤b ∧ w=z
  | .suit n k => 0<n ∧ n≤a ∧ 0<k ∧ k≤a ∧ k≤b ∧ w=z
  | .borrowerPaid n => w.debt.face=a-n ∧ w.debt.free=b ∧
    w.excessD+(a-w.debt.face)=z.excessD+n ∧ w.excessP=z.excessP
  | .suretyPaid n =>
    ∃ p, p≤a ∧ p≤b ∧ p≤n ∧ (p=a ∨ p=b ∨ p=n) ∧
    w.debt.face+p=a ∧ w.debt.free+p=b ∧ w.excessD=z.excessD ∧ w.excessP+p=z.excessP+n

theorem one (z x w) : add z x=some w ↔ At z x w := by
  obtain ⟨⟨a,b⟩,c,d⟩ := z
  obtain ⟨⟨f,g⟩,k,l⟩ := w
  cases x with
  | main n => simp [add,post,At,Option.map_eq_some',and_assoc];omega
  | guarantor n => simp [add,post,At,Option.map_eq_some',and_assoc,Nat.le_min];omega
  | suit n j =>
    simp [add,run,post,At,Option.map_eq_some',Option.bind_eq_some,and_assoc,Nat.le_min];omega
  | borrowerPaid n => simp [add,At];omega
  | suretyPaid n =>
    simp [add,At]
    constructor
    · intro h;exact ⟨min (min a b) n,by omega⟩
    rintro ⟨p,h⟩;omega

def applyAll (z : Balance) : List Event → Option Balance
  | [] => some z
  | x::xs => (add z x).bind fun y => applyAll y xs
inductive Course : Balance → List Event → Balance → Prop
  | nil (z) : Course z [] z
  | cons {z x y xs w} (first : At z x y) (more : Course y xs w) :
      Course z (x::xs) w

theorem course (z xs w) : applyAll z xs=some w ↔ Course z xs w := by
  induction xs generalizing z with
  | nil =>
    simp only [applyAll,Option.some.injEq]
    exact ⟨by rintro rfl; exact .nil _,fun h => by cases h;rfl⟩
  | cons x xs ih =>
    simp only [applyAll,Option.bind_eq_some,ih,one]
    exact ⟨fun ⟨_,a,b⟩ => .cons a b,fun h => by cases h with | cons a b => exact ⟨_,a,b⟩⟩

def incoming : List Event → Nat
  | [] => 0
  | .borrowerPaid n::xs | .suretyPaid n::xs => n+incoming xs
  | _::xs => incoming xs
def under : List Event → Nat
  | [] => 0
  | .suretyPaid n::xs => n+under xs
  | _::xs => under xs

theorem noDouble (z xs w) (h : applyAll z xs=some w) :
    w.debt.face + (incoming xs+z.excessD+z.excessP) = z.debt.face+w.excessD+w.excessP ∧
    w.debt.free + (under xs+z.excessP) = z.debt.free+w.excessP ∧
    w.debt.face≤z.debt.face ∧ w.debt.free≤z.debt.free := by
  have g := (course ..).mp h
  clear h
  induction g with
  | nil => simp [incoming,under,Nat.add_assoc]
  | @cons z x y ys w a _ ih =>
    cases x <;> simp [At,incoming,under] at a ⊢
    · rw [a.2.2] at ih;exact ih
    · rw [a.2.2.2] at ih;exact ih
    · rw [a.2.2.2.2.2] at ih;exact ih
    · omega
    obtain ⟨p,h⟩ := a;omega

theorem joint (z i j) :
    add z (.suit i j)=applyAll z [.main i,.guarantor j] ∧
    add z (.suit i j)=applyAll z [.guarantor j,.main i] := by
  by_cases h : 0<i ∧ i ≤ z.debt.face <;>
    by_cases k : 0<j ∧ j ≤ min z.debt.face z.debt.free <;>
    simp only [add,applyAll,run,post,h,k,if_true,if_false,Option.map,Option.bind,and_self]
end Dogma.Personal.Routes.Tape
