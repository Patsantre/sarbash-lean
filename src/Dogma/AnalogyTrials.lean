import Dogma.AnalogyResults
import Dogma.LastStepTests
set_option autoImplicit false
set_option maxRecDepth 16000
namespace Dogma.Priority.LastStep.Allocation.Trial
open LastStep.Tests (base b missing)
def m : Matter := ⟨b,19,72,15,1,2,2⟩
def supplier := duty m .provide
def buyer := duty m .buyerCost
def papers (c : Bond) := [Factor.foundations,.meaning,.faith,.reason,.fairness].map
  fun f => Reason.mk m c f .yes
def partialSet (c : Bond) := (papers c).take 4
def pair : List (Bond × Demand) := [(supplier,supplier.answer),(buyer,buyer.answer)]
def flag (z : Finding) := {base with law:=fun _ => {missing with similar:=z}}
def wrong := {m with original:={b with deal:=8}}
def letter (s : Matter) (z : Bond) (v : Evidence) := Reason.mk s z .fairness v

theorem separate :
    b.debtor=10 ∧ b.creditor=20 ∧
    supplier.answer=⟨20,10,.doAct,.service 15,2⟩ ∧
    buyer.answer=⟨10,20,.doAct,.money 1,2⟩ ∧
    paired base m (papers supplier ++ papers buyer)=pair ∧
    options base m (papers supplier ++ partialSet buyer)=[supplier] ∧
    options base m (letter wrong buyer .yes :: partialSet buyer)=[] ∧
    options base m (letter m supplier .yes :: partialSet buyer)=[] ∧
    options base m (letter m buyer .unknown :: papers buyer)=[] ∧
    options base m (letter m buyer .no :: papers buyer ++ papers supplier)=[supplier] := by
  repeat' first | apply And.intro | rfl

theorem earlierLaw :
    options (flag .missing) m (papers buyer)=[buyer] ∧
    options (flag .unknown) m (papers buyer)=[] ∧
    options (flag (.resolved ⟨6,2⟩)) m (papers buyer)=[] ∧
    options base wrong (papers buyer)=[] ∧
    options {base with law:=fun _ => {missing with principles:=.resolved ⟨6,2⟩}} m []=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Priority.LastStep.Allocation.Trial
