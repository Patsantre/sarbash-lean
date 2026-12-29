import Dogma.OptionalDesk
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
namespace Dogma.Guarantee.Desk.Required.Tests
open Call (sheet act file explanation prescribed)
def make (p : Call.Rule) (xs : List Call.Annexure) :=
  Desk.Trial.book {Pause.Maturity.Trial.x with
    copy:=Pause.Maturity.Trial.sent p 10,
    request:={file with main:={sheet with annexes:=xs},requested:=60},stamps:=[Review.old]}
def unknown := {act with conforms:=none}
def also := {explanation with conforms:=none}
def extra := make prescribed [act,also]
def two := {prescribed with required:=prescribed.required++prescribed.required}
theorem unrelated :
    entry extra=true ∧ resolved extra=true ∧ obey extra .quoted=none ∧
    form extra .quoted=some true ∧ form (make prescribed [also,act]) .quoted=some true ∧
    form (make prescribed [unknown,act]) .quoted=some true ∧
    form (make prescribed [unknown,also]) .quoted=none ∧
    form (make prescribed [also]) .quoted=some false ∧
    form (make prescribed [{unknown with form:=.copy}]) .quoted=some false ∧
    form (make {} [also]) .quoted=some true := by
  repeat' first | apply And.intro | rfl
theorem cannotSpendTwice :
    form (make two [act,also]) .quoted=some false ∧
    form (make two [act,unknown]) .quoted=none ∧
    form (make two [act,act,also]) .quoted=some true ∧
    form Desk.Trial.spoken .quoted=some false ∧ form Desk.Trial.spoken .advice=some true ∧
    form {extra with closed:=.unknown} .quoted=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Desk.Required.Tests
