import Dogma.PlaceRules



set_option autoImplicit false
namespace Dogma.Venue

theorem noPointer (v m p c a) (ok : isKind c=true)
    (absent : ¬ ∃ x, Contains v c x) :
    a ∈ answers v m p c ↔ Statutory v p c a := by
  have empty : ∀ x, ¬ Contains v c x := fun x h => absent ⟨x,h⟩
  rw [legal_iff]
  simp [ok,absent,empty]

theorem residualPlace (v m p c a) (ok : isKind c=true)
    (absent : ¬∃ x, Contains v c x) (rest : c.category=.residual) :
    a ∈ answers v m p c ↔ a = c.debtorHome.address := by
  rw [noPointer _ _ _ _ _ ok absent]
  simp [Statutory,rest]

theorem residence (v m p c a) (ok : isKind c=true)
    (absent : ¬∃ x, Contains v c x) (cash : c.category=.cash) :
    a ∈ answers v m p c ↔ a = c.creditorHomeAtBirth.address := by
  rw [noPointer _ _ _ _ _ ok absent]
  simp [Statutory,cash]

theorem realty (v m p c a site paper) (ok : isKind c=true)
    (absent : ¬∃ x, Contains v c x) (land : c.category=.immovable site paper) :
    a ∈ answers v m p c ↔ a = site := by
  rw [noPointer _ _ _ _ _ ok absent]
  simp [Statutory,land]

theorem storage (v m c a xs pickup) (ok : isKind c=true)
    (absent : ¬∃ x, Contains v c x)
    (entrepreneur : c.category=.goods (.short true xs pickup)) :
    a ∈ answers v m false c ↔ IsWarehouse false c xs a ∨
    ((¬ ∃ y, IsWarehouse false c xs y) ∧ a = c.debtorHome.address) := by
  rw [noPointer _ _ _ _ _ ok absent]
  simp [Statutory,entrepreneur]

theorem missingBank (v m p c) (ok : isKind c=true)
    (absent : ¬∃ x, Contains v c x) (bank : c.category=.bank [] none) :
    ¬ ∃ a, a ∈ answers v m p c := by
  rintro ⟨a,h⟩
  have := (noPointer v m p c a ok absent).mp h
  simp [Statutory,bank] at this

def prohibition := {pay with claim:={pay.claim with conduct:=.abstain}}
def shortAt (pos : Nat) := goods true [{store 2 with knownFrom:=some ⟨2,pos⟩}] false

theorem moveOnePosition :
    place (shortAt 1) = [31] ∧ place (shortAt 2) = [11] ∧
    inquire .quote .all false [shortAt 1,shortAt 2] = [31,11] ∧
    place {pay with creditorHomeAtBirth:=.individual 55} = [55] ∧
    place pay = [21] ∧ place {pay with category:=.bank [] none} = [] ∧
    place {pay with category:=.residual} = [] ∧
    place prohibition = [] ∧
    place {prohibition with category:=.residual} = [11] ∧
    place {prohibition with category:=.residual,debtorHome:=.company 12} = [12] ∧
    place (setAddress {prohibition with category:=.residual} 55) = [55] ∧
    place (setAddress (land 31 81) 52) = [52] := by decide

end Dogma.Venue
