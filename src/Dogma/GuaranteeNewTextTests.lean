import Dogma.GuaranteeNewText
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Guarantee.Revision.Redraft.Example
def original : Edition := ⟨10,bank400,{terms with powers:=[.decrease]}⟩
def next (n : Nat) : Edition := ⟨11,changeSum bank400 n,original.right⟩
def whole (n : Nat) : Amendment :=
  ⟨original,11,{withdrawal with action:=.set n,how:=.replacement},.replacement (changeSum bank400 n)⟩
def note (n : Nat) : Amendment :=
  ⟨original,11,{withdrawal with action:=.set n,how:=.addition},.addition n⟩
def atTime (v : Edition) (w a : Amendment) (t : Moment := ⟨14,2⟩) (clock := Clock.receipt) :=
  replacement v w 400 [9] [⟨a,letter⟩] t clock
def decideOn (w : Amendment) := atTime original w w
theorem twoPaths :
    whole 300≠note 300 ∧ decideOn (whole 300)=some (next 300) ∧
    decideOn (note 300)=some (next 300) ∧ decideOn (note 500)=none ∧
    decideOn {note 300 with paper:=.addition 200}=none ∧
    decideOn {whole 300 with paper:=.replacement {changeSum bank400 300 with secured:=12}}=none ∧
    decideOn {whole 300 with paper:=.replacement {changeSum bank400 300 with last:=21}}=none ∧
    decideOn {note 300 with paper:=(whole 300).paper}=none ∧
    decideOn {whole 300 with next:=10}=none := by
  repeat' first | apply And.intro | rfl | decide

theorem consent :
    result (note 200).offer original.right [9] [letter] ⟨14,2⟩=.granted ∧
    atTime original (note 200) (note 300)=none ∧
    atTime original (note 200) (note 200)=some (next 200) ∧
    atTime original (note 300) (whole 300)=none ∧
    atTime {original with number:=9} (note 300) (note 300)=none ∧
    atTime (next 300) (note 200) (note 200)=none ∧
    atTime original (note 300) (note 300) ⟨14,1⟩=none ∧
    atTime original (note 300) (note 300) ⟨14,1⟩ .dispatch=some (next 300) ∧
    replacement original (whole 300) 400 [] [⟨whole 300,letter⟩] ⟨14,2⟩ .receipt=none ∧
    replacement original (whole 300) 400 [9] [⟨whole 300,{letter with signer:=2}⟩] ⟨14,2⟩ .receipt=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Revision.Redraft.Example
