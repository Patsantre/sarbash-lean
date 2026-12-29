import Dogma.OffsetLocalPaperTests
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 44000
namespace Dogma.Offset.Register.Audit.Catalog.Trial
def mismatch : Source :=
  {source q q with acts:=fun _ => some q,copies:=fun _ => some ⟨21,q.d.notice.what⟩}
def old : Source := source q q [{lot c with born:=⟨7,1⟩}]
def separate : Source := source q q [{lot (debt 203 25 true 7 8) with born:=⟨7,1⟩}]
def checkAt (d : Moment) (es : List Event := [received q]) :=
  balances separate {} .either es d [(203,7),(204,7)]
def payment (p : Nat) := {sent c.b 25 59 with time:=⟨7,p⟩}
def gap (x : Option Amount) : Except Fault (List Report) :=
  .ok [((false,false),some (none,[x,none]))]
def emptyRoll : Roll := ⟨{},[],none⟩

theorem notices :
    verify mismatch 132=some (.wrongText 132) ∧ docs mismatch 132=none ∧
    ask mismatch [received q]=wrong (.wrongText 132) ∧ verify (source q q) 132=none := by
  repeat' first | apply And.intro | rfl

theorem presence :
    position old emptyRoll ⟨6,0⟩ (203,7)=.future ⟨7,1⟩ ∧
    position old emptyRoll ⟨7,1⟩ (203,7)=.conflict ∧
    position separate emptyRoll ⟨7,1⟩ (204,7)=.missing ∧
    checkAt ⟨6,0⟩=gap none ∧ checkAt ⟨7,0⟩=gap none ∧
    checkAt ⟨7,1⟩=gap (some (0,0,25)) ∧
    checkAt ⟨7,0⟩ [payment 1]=gap none ∧
    checkAt ⟨7,1⟩ [payment 0]=refused 59 (203,7) ∧
    checkAt ⟨7,1⟩ [payment 1]=gap (some (25,0,0)) ∧
    checkAt ⟨7,1⟩ [payment 2]=gap (some (0,0,25)) ∧
    checkAt ⟨7,2⟩ [payment 2]=gap (some (25,0,0)) := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Register.Audit.Catalog.Trial
