import Dogma.CommonPaperPlace
set_option autoImplicit false
namespace Dogma.CommonFrame.Paper.Probe
open Unity.Paper
def sheet := [buys,sells]
def owner (n : Person) := {start.bond with creditor:=n}
def right (n : Person) : Demand := ⟨n,6,.doAct,.money 1,75⟩
def same : Picture := ⟨owner 6,some (right 6),.retained⟩
def other : Picture := ⟨owner 9,some (right 9),.separate⟩
def terms : Terms := ⟨.together,some [⟨.law,7⟩],some ⟨8,8⟩⟩
def tender (t : Moment) (n w : Nat) : Quality.Event :=
  ⟨⟨30,17,t,⟨7,6,n,.money 1,75⟩⟩,w,false⟩

theorem preserved :
    read true start ⟨8,1⟩ sheet=some same ∧
    roles (move true start buys) (right 6)=true ∧
    describes (pair held) (right 6)=false ∧
    read true start ⟨8,2⟩ sheet=some other ∧
    describes (pair (supports (move true (move true start buys) sells))) (right 9)=true ∧
    read false start ⟨8,1⟩ sheet=some ⟨owner 6,none,.ended⟩ ∧
    read false start ⟨8,2⟩ sheet=some ⟨owner 9,none,.ended⟩ ∧
    read true start ⟨8,2⟩ [buys,{sells with what:={sells.what with seller:=3}}]=none ∧
    read true start ⟨8,2⟩ [sells,buys]=none := by
  repeat' first | apply And.intro | rfl

def inspect (v : Bool) (d k n w : Nat) (a := terms) :=
  assess v start sheet (right n) a (tender ⟨d,k⟩ n w)

theorem moveAt :
    inspect true 8 1 6 7=some (same,.sameHolder) ∧
    inspect true 8 1 9 7=some (same,.sameHolder) ∧
    inspect true 8 2 9 7=some (other,.offered true) ∧
    inspect true 8 2 9 8=some (other,.offered false) ∧
    inspect true 8 2 6 7=some (other,.offered false) ∧
    inspect true 9 0 9 7=some (other,.offered false) ∧
    inspect true 8 2 9 7 {terms with rules:=none}=some (other,.incomplete) ∧
    inspect true 8 2 9 7 {terms with window:=none}=some (other,.incomplete) ∧
    inspect false 8 2 9 7=some (⟨owner 9,none,.ended⟩,.ended) := by
  repeat' first | apply And.intro | rfl
end Dogma.CommonFrame.Paper.Probe
