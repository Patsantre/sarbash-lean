import Dogma.AfterPosition
import Dogma.AfterBurdenNet
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
namespace Dogma.Guarantee.Main.AfterBurden.Timing
open Example
def laterObjection : Calendar := ⟨pos 6,pos 6,pos 6⟩
def filedBefore := {first with filing:=some (pos 5),initiation:=6,retained:=false,defense:=false}

theorem sameClaim :
    assess journey laterObjection (pos 1)=none ∧
    assess journey laterObjection (pos 2)=some {first with retained:=false,defense:=false} ∧
    assess journey laterObjection (pos 4)=
      some {first with initiation:=6,retained:=false,defense:=false} ∧
    assess journey laterObjection (pos 5)=some filedBefore ∧
    assess journey laterObjection (pos 6)=some Example.prior ∧
    assess journey laterObjection (pos 7)=some last ∧
    filedBefore.filing=Example.prior.filing ∧ filedBefore.defense=false ∧ Example.prior.defense=true ∧
    burden filedBefore=6 ∧ burden Example.prior=46 ∧ burden last=16 ∧
    maySeek Example.prior 40=true ∧ maySeek last 11=false ∧ maySeek last 10=true := by
  repeat' first | apply And.intro | rfl

theorem noAction :
    assess quiet laterObjection (pos 6)=some idle ∧
    assess quiet ⟨pos 6,pos 7,pos 6⟩ (pos 6)=some {idle with defense:=false} ∧
    assess quiet ⟨pos 6,pos 6,pos 7⟩ (pos 6)=some {idle with available:=none} ∧
    assess quiet ⟨pos 6,pos 6,pos 7⟩ (pos 7)=some idle ∧
    assess quiet ⟨pos 7,pos 6,pos 6⟩ (pos 6)=some {idle with retained:=false,defense:=false} ∧
    maySeek {idle with defense:=false} 1=false ∧ maySeek {idle with available:=none} 1=false ∧
    assess {quiet with position:={step with contract:=8}} laterObjection (pos 6)=none ∧
    assess {quiet with position:={step with claimant:=1}} laterObjection (pos 6)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Main.AfterBurden.Timing
