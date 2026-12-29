import Dogma.SeparatePleas
import Dogma.VaryingSidesTests
set_option autoImplicit false
namespace Dogma.Plural.Defence.Personal.Tests
open Formation
def expiration : Item Basis := ⟨30,3,⟨4,2⟩,⟨8,40,20,.parties [10],.elapsed false⟩⟩
def invalid := {expiration with what:={expiration.what with fact:=.invalid}}
def signed : Item Statement := ⟨31,3,⟨4,3⟩,⟨some 50,30,10,10,some ⟨4,4⟩⟩⟩
def channel (n : Nat) (why : Item Basis) (x : Item Statement) (d : Person) :=
  (credit Formation.Tests.b Formation.Tests.first).bind fun f =>
    inspect ⟨f,20,50,⟨3,1⟩,⟨4,n⟩,[why],[x]⟩ d

theorem moments :
    channel 1 expiration signed 10=some .ordinary ∧
    channel 2 expiration signed 10=some .openPlea ∧
    channel 3 expiration signed 10=some .stated ∧
    channel 4 expiration signed 10=some .recorded ∧
    channel 4 expiration signed 11=some .ordinary ∧
    channel 4 invalid signed 10=some .invalid ∧ channel 4 invalid signed 11=some .ordinary ∧
    channel 4 {invalid with what:={invalid.what with scope:=.shared}} signed 11=some .invalid ∧
    channel 4 {expiration with what:={expiration.what with fact:=.elapsed true}} signed 10=
      some .ordinary := by
  repeat' first | apply And.intro | rfl

def ask (x : Item Statement) := channel 4 expiration x 10
theorem personalOnly :
    ask {signed with what:={signed.what with docket:=none}}=some .openPlea ∧
    ask {signed with what:={signed.what with docket:=some 51}}=some .openPlea ∧
    ask {signed with time:=⟨4,1⟩}=some .openPlea ∧
    ask {signed with time:=⟨4,2⟩}=none ∧
    ask {signed with what:={signed.what with who:=11}}=some .openPlea ∧
    ask {signed with what:={signed.what with ground:=29}}=some .openPlea ∧
    channel 4 {expiration with deal:=8} signed 10=some .ordinary ∧
    channel 4 {expiration with what:={expiration.what with source:=41}} signed 10=some .ordinary ∧
    channel 4 {expiration with what:={expiration.what with debt:=9}} signed 10=some .ordinary ∧
    channel 4 {expiration with what:={expiration.what with holder:=21}} signed 10=some .ordinary := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Defence.Personal.Tests
