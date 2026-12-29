import Dogma.NamedSurety
set_option autoImplicit false
namespace Dogma.Third.Mention.Tests

def f : File :=
  ⟨postponement,[⟨10,1⟩,⟨20,1⟩],[postponement],[consent],[consent],⟨2,1⟩⟩
def responsibility := promise postponement
def only : Option (Bond × List Bond) := some (responsibility,[])
def both := some (responsibility,[Contractual.surety])
def knownPaper (g : Item Security) := inspect {f with papers:=[g],archive:=[g]}
def reverse := {consent with what:={consent.what with
  agreement:=⟨20,30,[],1,[⟨30,1⟩,⟨20,1⟩]⟩}}
def smaller := {consent with what:={consent.what with limit:=50}}
def wrong := {consent with what:={consent.what with
  agreement:=⟨30,20,[],1,[⟨30,2⟩,⟨20,1⟩]⟩}}

theorem separate :
    inspect {f with cut:=⟨1,0⟩}=none ∧
    inspect {f with cut:=⟨1,1⟩}=only ∧
    inspect {f with papers:=[]}=only ∧
    inspect f=both ∧ knownPaper reverse=both ∧
    knownPaper wrong=only ∧
    knownPaper {consent with what:={consent.what with debt:=16}}=only ∧
    inspect {f with papers:=[smaller]}=none ∧
    knownPaper smaller=some (responsibility,[{Contractual.surety with units:=50}]) ∧
    inspect {f with signers:=[⟨10,1⟩,⟨30,1⟩]}=none ∧
    inspect {f with primary:={postponement with what:={postponement.what with amount:=70}}}=
      none ∧
    inspect {f with papers:=[consent,consent]}=none := by
  repeat' first | apply And.intro | rfl

theorem noLoan :
    Formation.issued (first f) responsibility=true ∧
    Formation.issued (first f) Contractual.surety=false ∧
    Formation.issued (first f) {responsibility with debtor:=30}=false ∧
    Formation.issued (first f) {responsibility with creditor:=30}=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Third.Mention.Tests
