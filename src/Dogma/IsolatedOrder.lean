import Dogma.MeasureInstant
set_option autoImplicit false
namespace Dogma.Redress.ExchangeFile.Recovery.Examples.Order
open Exchange

def consider (when : Nat) : Fault.File :=
  ⟨⟨false,false,none,.unrelated,.general⟩,{first with event:=atPos when},
    ⟨atPos 3,.yes⟩,some (atPos 3,.simple),⟨⟨atPos 3,.no⟩,⟨atPos 3,.yes⟩⟩,[],none⟩
def incident := {x with atTime:=atPos 3}
def ledger := pay [sent claim10 4 12 (atPos 4),sent claim10 5 13 (atPos 5)]
def notice := {letter .suspend with declaration:={(letter .suspend).declaration with time:=atPos 2}}
def reverse := {(against .suspend) with action:=notice,loss:={(against .suspend).loss with atTime:=atPos 3}}
def own (when : Nat) := compensation ledger (consider when) incident (atPos 6)
def combined (when : Nat) :=
  bothWays .both ledger (consider when) incident notice reverse (atPos 6)

theorem onlyTime :
    own 2=some (claim10,⟨9,1,0⟩) ∧ own 3=own 2 ∧
    classify ledger notice (atPos 6) false reverse=some ⟨price 40,atPos 2,.none⟩ ∧
    combined 2=some ((claim10,⟨9,1,0⟩,true),none) ∧ combined 3=none := by
  repeat' first | apply And.intro | rfl

theorem sharp (k) (h : own k=some (claim10,⟨9,1,0⟩)) :
    combined k=some ((claim10,⟨9,1,0⟩,true),none) ↔ k≤2 := by
  have e := (relation ..).mp onlyTime.2.2.2.1
  have clock : (consider k).breach.event.through notice.declaration.time=true ↔ k≤2 := by
    change (atPos k).through (atPos 2)=true ↔ _
    simp [Moment.through_iff,atPos]
  rw [combined,relation,clock]
  exact ⟨fun a => a.1,fun a => ⟨a,e.2.1,e.2.2.1,e.2.2.2.1,h,e.2.2.2.2.2⟩⟩

end Dogma.Redress.ExchangeFile.Recovery.Examples.Order
