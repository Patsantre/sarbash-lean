import Dogma.DeskNominalForm
import Dogma.OptionalDeskTrials
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
namespace Dogma.Guarantee.Desk.Required.Expression.Trial
open Call (act file sheet prescribed explanation)
def letter (xs : List Call.Annexure) : Call.Request :=
  {file with main:={sheet with annexes:=xs}}
def signed (p : Call.Rule) := Reliance.Trial.make {Reliance.Trial.sent with filing:=p}
def page8 (v : Option Bool) := {explanation with conforms:=v, stated:=[]}
def base : Desk.Case :=
  {Desk.Trial.book {Pause.Maturity.Trial.x with
    copy:=signed prescribed, request:=letter [act,page8 none], stamps:=[Review.old]} with cut:=⟨16,1⟩}
def replace (q : _) :=
  let d := Reliance.Trial.make {base.file.copy.sent with
    text:={base.file.copy.sent.text with quantity:=q}}
  {base with file:={base.file with copy:=d}}
def sumCase := replace (.add (.fixed 40) (.fixed 60))
def less := replace (.add (.fixed 40) (.fixed 59))
def floating := replace (.observed 7)
def switched := replace (.fromDay 10 (.fixed 100) (.fixed 99))
def absentPage := {sumCase with file:={sumCase.file with request:=letter [page8 none]}}

theorem comparison :
    Required.form base .quoted=some true ∧
    Required.form sumCase .quoted=none ∧
    Reliance.result sumCase.file.copy ⟨9,1⟩ silent=some (.nominal 100) ∧
    Reliance.result sumCase.file.copy ⟨11,1⟩ silent=some (.nominal 100) ∧
    answer sumCase .both silent .quoted=some true ∧
    answer absentPage .both silent .quoted=some false ∧
    inspect less .quoted=some true ∧ answer less .both silent .quoted=none ∧
    inspect floating .quoted=some true ∧ answer floating .both silent .quoted=none := by
  repeat' first | apply And.intro | rfl

theorem twoDays :
    Review.point (main switched).sent=⟨9,1⟩ ∧ receipt switched=⟨11,1⟩ ∧
    Reliance.result switched.file.copy (receipt switched) silent=some (.nominal 99) ∧
    answer switched .dispatch silent .quoted=some true ∧
    answer switched .receiptTime silent .quoted=none ∧
    answer switched .both silent .quoted=none ∧
    inspect switched .quoted=some true := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Desk.Required.Expression.Trial
