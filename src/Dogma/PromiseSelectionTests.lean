import Dogma.PromiseSelection
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace Dogma.Personal.Promise.Selection.Tests
open Window (owed)
def left : Record := ⟨old.debt,some ⟨3,1⟩⟩
def right : Record := ⟨fresh.debt,some ⟨3,2⟩⟩
def twice : Inventory := ⟨.yes,[right,left]⟩
def money : Description := ⟨1,0,some (.money 1),none,none,none⟩
def sooner := {money with date:=some ⟨3,1⟩}
def wrong := {right with bond:=left.bond}
def loss : Record := ⟨harm,none⟩
def accident : Description := ⟨1,0,none,none,some 25,none⟩
def offer : Offer := ⟨100,2,sooner,⟨1,1⟩,.writtenAgreement⟩
def test (c : Offer) (x := owed old) (t := Moment.mk 3 3) :=
  claim c twice x t

theorem recognize :
    select money twice=none ∧ select sooner twice=some left ∧
    select sooner ⟨.yes,[left,left,right]⟩=some left ∧
    select sooner ⟨.yes,[left,wrong,right]⟩=none ∧
    select sooner {twice with complete:=.unknown}=none ∧
    select {sooner with debtor:=2} twice=none ∧
    select {money with size:=some 80} twice=some right ∧
    select accident ⟨.yes,[left,loss]⟩=some loss ∧
    select accident ⟨.yes,[loss,{left with bond:={left.bond with source:=25}}]⟩=none ∧
    select accident twice=none ∧
    select {money with date:=none} ⟨.yes,[left]⟩=some left := by
  repeat' first | apply And.intro | rfl
theorem demand :
    test offer=some ⟨1,2,100,7,.money 1,70⟩ ∧
    test offer (owed old) ⟨3,1⟩=none ∧ test offer (owed old) ⟨3,2⟩=test offer ∧
    test offer (owed fresh)=none ∧
    test {offer with description:=money}=none ∧
    test {offer with form:=.oralAgreement}=none ∧
    test {offer with surety:=0}=none ∧
    test offer (owed {old with defaultAt:=some ⟨3,1⟩})=none ∧
    test offer (owed {old with born:=⟨3,2⟩})=none ∧
    test offer (owed {old with debt:={old.debt with source:=99}})=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Promise.Selection.Tests
