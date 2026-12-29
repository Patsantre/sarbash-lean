import Dogma.PaymentCompletion
import Dogma.PriorityCompletion


set_option autoImplicit false
namespace Dogma.Destination.Quota.TestsMore

def a := debt 7 47 1 (some 5)
def b := debt 8 61 2 (some 8)
def small := [a,b]
def left : Account := ⟨a,⟨3,8,36,0⟩,none⟩
def right : Account := ⟨b,⟨5,11,45,0⟩,none⟩
def view (r : Rule) (n : Nat) (s : Signal) (x : Account) :=
  (inAccount .fixedLast small r (paid n) s usual x).map Components.Parts.capital

theorem onHold :
    view {} 29 (named 7) left=some 18 ∧ view {} 29 (named 7) right=some 45 ∧
    view {} 29 (named 8) left=some 36 ∧ view {} 29 (named 8) right=some 32 ∧
    amounts (report {} (paid 53) small (named 7) usual)=(47,0,0,6,some .carry) ∧
    view {} 53 (named 7) left=none ∧ view {} 53 (named 7) right=none ∧
    view extended 53 (named 7) left=some 0 ∧ view extended 53 (named 7) right=some 45 ∧
    amounts (report extended (paid 53) small (named 7) usual)=(47,6,0,0,none) := by
  repeat' first | apply And.intro | rfl

def x := debt 7 30 1 (some 5)
def y := debt 8 45 2 (some 5)
def z := debt 9 75 3 (some 5)
def es := [x,y,z]

theorem fractional :
    selected .connected {} (paid 31) es .absent usual=
      some ⟨.equalTerms,150,[⟨x,930⟩,⟨y,1395⟩,⟨z,2325⟩],0⟩ ∧
    amounts (best es {} usual 31)=(0,0,0,31,some .fraction) ∧
    amounts (best es {} usual 30)=(6,9,15,0,none) ∧
    (best es {} usual 30).rows=[⟨x,6⟩,⟨y,9⟩,⟨z,15⟩] ∧
    scale 150 [⟨y,9⟩,⟨x,6⟩,⟨z,15⟩] ≠ top 30 es := by
  repeat' first | apply And.intro | rfl | decide

def u := debt 8 23 1 (some 2) true
def v := debt 9 19 1 (some 4) true
def e := debt 10 13 1 (some 10)
def f := debt 11 37 1 (some 11)
def g := debt 12 16 1 (some 12)
def five := [u,v,e,g,f]
def done := [Share.mk e 13,⟨f,37⟩,⟨g,16⟩,⟨u,23⟩,⟨v,4⟩]
theorem allFive :
    (best five extended usual 93).rows=done ∧
    (best five.reverse extended usual 93).rows=done ∧
    (best five extended usual 93).held=0 ∧
    (best five {} usual 93).held=80 ∧
    (best five extended ⟨plain,⟨.yes,.no⟩⟩ 93).held=93 := by
  repeat' first | apply And.intro | rfl

end Dogma.Destination.Quota.TestsMore
