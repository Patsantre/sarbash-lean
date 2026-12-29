import Dogma.RequiredUnknownSite
import Dogma.RequiredConductTests

set_option autoImplicit false
namespace Dogma.SingleConform.Instruction.NoAddress.Tests
open Standard Standard.Conform Quality Revision

def op : Moment := ⟨2,0⟩
def due : Moment := ⟨4,0⟩
def s : Cash.Extra := ⟨41,op,42,7,op,due,[⟨.term,13⟩],13⟩
def journal (day : Nat) (es : List Life.Event) : Integrated.Request :=
  let raw : Life.History := ⟨⟨73,2,1,3,4,10,true⟩,day,⟨41,73,2,0,.opened⟩::es⟩
  Integrated.Tests.recorded ⟨⟨raw,some day,OutsideRole.rules⟩,{},{}⟩
def live := journal 2 []
def o := Cash.order live.input.story.raw.terms s
def gap := {o with atPlace:=[]}
def conflict := {o with atPlace:=[⟨.term,13⟩,⟨.law,14⟩]}

theorem stillKnown :
    prescribes .jointly gap op op = none ∧
    known gap op op = some ⟨⟨2,1,.doAct,.money 7,10⟩,⟨2,1⟩,due⟩ ∧
    known conflict op op = none ∧ known {gap with due:=op} op op = none ∧
    candidate gap op op (proposed gap due 13) = true ∧
    candidate gap op op (proposed gap ⟨4,1⟩ 13) = false ∧
    candidate gap op op (proposed gap op 14) = false := by
  repeat' first | apply And.intro | rfl

theorem everySite (v : Fallback) :
    Necessary v gap op op (fun e => e.act.time.through due = true) ∧
    ¬ Necessary v gap op op (fun e => e.act.time.through ⟨3,9⟩ = true) ∧
    ¬ Necessary v gap op op (fun e => e.place = 13) ∧
    Fill v gap op op [⟨.term,13⟩] (proposed gap due 13) ∧
    ¬ Fill v gap op op [⟨.term,14⟩] (proposed gap due 13) := by
  refine ⟨(deadline ..).mpr ⟨rfl,rfl⟩,?_,noFixedSite v gap op op 13,
    there v gap op op rfl due 13 rfl rfl,?_⟩
  · intro h
    have bad : due.through ⟨3,9⟩ = true := ((deadline ..).mp h).2
    cases bad
  intro h
  have bad : (14 : Nat) = 13 := (address_iff ..).mp h.2.2.2.2.2.2.2
  contradiction

end Dogma.SingleConform.Instruction.NoAddress.Tests
