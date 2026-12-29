import Dogma.TwoGifts
set_option autoImplicit false
namespace Dogma.Bilateral.Intent.Tests

def article := Sale.transfer Sale.terms
def cash := Sale.fee Sale.terms
def purchase : File := ⟨article,cash,Sale.give,Sale.pay,
  [⟨10,article,.inReturn cash⟩,⟨20,cash,.inReturn article⟩],.yes⟩
def gift := {cash with deal:=8,source:=12}
def unrelated : File := ⟨article,gift,Sale.give,{Sale.pay with deal:=8},
  [⟨10,article,.give⟩,⟨20,article,.accept⟩,⟨20,gift,.give⟩,⟨10,gift,.accept⟩],.no⟩

theorem twins :
    movements purchase=movements unrelated ∧
    sale purchase Sale.Signed.book Sale.Signed.file=true ∧
    separate purchase=false ∧ separate unrelated=true ∧ dealing unrelated=false ∧
    sale unrelated Sale.Signed.book Sale.Signed.file=false := by
  repeat' first | apply And.intro | rfl

theorem insufficient :
    dealing {purchase with tied:=.unknown}=false ∧
    dealing {purchase with words:=[⟨10,article,.give⟩,⟨20,cash,.inReturn article⟩]}=false ∧
    dealing {purchase with words:=[⟨10,article,.inReturn gift⟩,⟨20,cash,.inReturn article⟩]}=false ∧
    dealing {purchase with words:=⟨20,article,.refuse⟩::purchase.words}=false ∧
    separate {unrelated with tied:=.unknown}=false ∧ separate {unrelated with tied:=.yes}=false ∧
    separate {unrelated with words:=[]}=false ∧
    separate {unrelated with words:=[⟨10,article,.give⟩,⟨20,article,.refuse⟩,
      ⟨20,gift,.give⟩,⟨10,gift,.accept⟩]}=false ∧
    separate {unrelated with words:=⟨20,article,.accept⟩::(unrelated.words.drop 1)}=false ∧
    separate {unrelated with second:=Sale.pay}=false ∧
    separate {unrelated with first:={Sale.give with what:={Sale.give.what with recipient:=21}}}=false ∧
    separate {unrelated with second:={unrelated.second with uid:=Sale.give.uid}}=false := by
  repeat' first | apply And.intro | rfl

theorem hidden :
    ¬ ∃ check : List (Key × Moment × Delivery) → Bool,
      ∀ f : File, check (movements f)=dealing f := by
  rintro ⟨check,h⟩
  have a := h purchase
  rw [twins.1,h] at a
  change false=true at a
  contradiction
end Dogma.Bilateral.Intent.Tests
