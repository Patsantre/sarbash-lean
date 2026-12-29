import Dogma.RenewalOwnPaper
import Dogma.RenewalPersonsTests
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 17000
namespace Dogma.Renewal.Supplement.Version.Accessory.Tests
open Security
open Persons.Tests (old date sign invoice paid)
def change : Change := ⟨⟨5,[]⟩,⟨6,[]⟩⟩
def other : Change := ⟨⟨5,[]⟩,⟨7,[]⟩⟩
def terms : Terms := {old 90 with due:=⟨12,0⟩}
def base := sign terms {terms with b:={terms.b with key:=8}}
def place : Annex := ⟨base,change,change,change⟩
def just (m : Obligations.Security.Method) (n : Person) (yes : Bool) : Version.File :=
  ⟨⟨terms,[],.yes⟩,change.first,linked base m n 81 10,yes,[]⟩
def charge := just .penalty 2
def sure := just .surety 6 true
def signed6 : Assent := ⟨81,7,8,6,3,date,true,terms,false,base.second,date,.surety,10⟩
def signedFile (z : Change) := {sure with consents:=[(signed6,z)]}

theorem cases :
    Version.report .broad place date (charge true)=none ∧
    assess .broad place date (charge true)=some ([replacement place],.linked) ∧
    assess .broad place date (charge false)=some ([replacement place],.released) ∧
    assess .strict place date (charge true)=some ([original place],.unchanged) ∧
    assess .broad {place with creditor:=other} date (charge true)=
      some ([original place],.unchanged) ∧
    state .broad place date (charge true)=some .carried ∧
    state .broad place date (charge false)=some .released ∧
    state .strict place date (charge true)=none ∧
    state .broad place date sure=some .released ∧
    state .broad place date (just .pledge 9 true)=some .released ∧
    state .broad place date (signedFile change)=some .carried ∧
    state .broad place date (signedFile other)=some .released := by
  repeat' first | apply And.intro | rfl

theorem time :
    missed .broad place ⟨12,0⟩ (charge true)=false ∧
    missed .broad place ⟨12,1⟩ (charge true)=true ∧
    missed .broad place ⟨12,1⟩ (charge false)=false ∧
    missed .broad place ⟨12,1⟩ (signedFile change)=false ∧
    state .broad place ⟨4,99⟩ (charge true)=none ∧
    state .broad place date {charge true with prior:=⟨4,[]⟩}=none ∧
    state .broad place date {charge true with history:={paid 10 with original:={terms with b:=(old 100).b}}}=
      some .carried ∧
    state .broad place date {charge true with history:={paid 9 with original:={terms with b:=(old 100).b}}}=none ∧
    state .broad place date (just .independentGuarantee 6 true)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Renewal.Supplement.Version.Accessory.Tests
