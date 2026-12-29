import Dogma.SetoffMandatesTests




set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 7000000
namespace Dogma.Offset.Mandates.Tests

def gap := endOf prior.uid ⟨8,2⟩
def hasAt (k : Moment) :=
  file.pair.delegated.map fun t => t.frame.directions.any (alive gap t k)

theorem interrupted :
    hasAt ⟨8,1⟩ = some true ∧ hasAt ⟨8,2⟩ = some false ∧
    hasAt ⟨8,99⟩ = some false ∧ hasAt ⟨9,1⟩ = some true ∧
    hasAt receipt = some true ∧ inspect gap [prior,fresh]=lastOnly z60 ∧
    (Mandates.compare file gap .enough {} .whole).2=some z60 ∧
    (Mandates.compare file gap .same {} .whole).2=none ∧
    (Mandates.compare file (copies gap) .enough {} .whole).2=none := by
  repeat' first | apply And.intro | rfl



theorem noReopen :
    let b := bothDays laterCmd
    post .sendReceipt {} .same {} .part b hand (opening b) = some z58 ∧
    post .sendReceipt {} .enough {} .part b hand z58.balance = none ∧
    post .sendReceipt {} .enough {} .part b hand (opening b) = some z58 ∧
    close z58.balance 1 = some ⟨0,1,41,59⟩ := by
  intro b
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Mandates.Tests
