import Dogma.DelayDeposit


set_option autoImplicit false
namespace Dogma.Overdue.Parts
structure Slice where
  due : Nat
  size : Nat
  deriving Repr, DecidableEq

def owed (d : Nat) : List Slice → Nat
  | [] => 0
  | x::xs => (if x.due<d then x.size else 0)+owed d xs
def balance (b : Book) (xs : List Slice) (d : Nat) := owed d xs-delivered b d
theorem step (d : Nat) (x : Slice) (xs : List Slice) :
    owed (d+1) (x::xs)-owed d (x::xs)=
      (if x.due=d then x.size else 0)+(owed (d+1) xs-owed d xs) := by
  have mono (ys : List Slice) : owed d ys≤owed (d+1) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      simp only [owed]
      split <;> split <;> omega
  have := mono xs
  simp only [owed]
  split <;> split <;> split <;> omega

def starts (f : Nat → Nat) (opened cut : Nat) :=
  (List.range (cut+1)).filter fun d =>
    decide (opened<d ∧ f (d-1)=0 ∧ 0<f d)

theorem range (n d : Nat) : d ∈ List.range n ↔ d<n := by
  induction n with
  | zero => change d ∈ ([] : List Nat) ↔ d<0; simp
  | succ n ih =>
    rw [Forfeit.rangeNext,Joint.append,ih]
    simp
    omega

theorem member (f o c d) : d ∈ starts f o c ↔
    o<d ∧ d≤c ∧ f (d-1)=0 ∧ 0<f d := by
  simp only [starts,List.mem_filter,range,decide_eq_true_eq]; omega

def sample (x t : Nat) : Book := {Trials.file 0 with payments:=[Trials.remittance 5 t 0 x]}
def series (x t : Nat) := balance (sample x t) [⟨2,5000⟩,⟨4,5000⟩]
def charge (x t last : Nat) := do
  if last<3 || (sample x t).complete<last then none else
    let f := series x t
    let v := starts f 1 last
    let y ← price (fun d => some (f d)) Trials.historical 3 (last-2) 365 (fun _ => 365)
    return [v.length,v.getD 0 0,v.getD 1 0,y]

theorem breaks :
    charge 5000 3 6=some [2,3,5,150] ∧
    charge 5000 3 5=some [2,3,5,100] ∧
    charge 5000 3 4=some [1,3,0,50] ∧
    charge 5000 4 6=some [1,3,0,200] ∧
    charge 4900 3 6=some [1,3,0,153] ∧
    charge 5000 2 6=some [1,5,0,100] ∧
    charge 10000 2 6=some [0,0,0,0] ∧ charge 10000 2 11=none := by
  repeat' first | apply And.intro | rfl

def settle (x i y : Nat) := do
  let n ← Trials.gross x
  let z := Forfeit.Court.Total.split .common .offset n 220 i y
  return [n,z.leftFee,z.leftHarm,openAmount (Trials.file x) 4]
def supplement (cost x : Nat) := do
  let n ← Trials.gross x
  let z := Injury.Selection.comparison .offset n cost 0 0
  return [z.1,z.2,z.1+z.2]
theorem checks :
    settle 5000 20 10=some [150,130,60,5000] ∧
    settle 5000 160 10=some [150,0,50,5000] ∧
    supplement 149 5000=some [150,0,150] ∧ supplement 150 5000=some [150,0,150] ∧
    supplement 151 5000=some [150,1,151] := by decide
end Dogma.Overdue.Parts
