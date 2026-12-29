import Dogma.DefenceCases



set_option autoImplicit false
namespace Dogma.Plural.Defence
def personalDeceit : Point → Bool
  | .deceit .. => true
  | _ => false

theorem shareable (f : File) (t : Moment) (p q : Person) (r : Reason)
    (h : owns f t p r = true) (s : r.belongs = .shared) (other : q ∈ f.group.payers.ids)
    (notDeceit : personalDeceit r.point = false) : owns f t q r = true := by
  apply joint f t p q r h s other
  have v := ((owns_iff ..).mp h).2.2.2.2.2.2
  cases z : r.point <;> simp [ground,valid,s,z,personalDeceit] at notDeceit v ⊢ <;> exact v

def sharedByAll (f : File) (t : Moment) (r : Reason) :=
  f.group.payers.ids.all (fun p => owns f t p r)
def partialScope (f : File) (t : Moment) (r : Reason) :=
  f.group.payers.ids.any (fun p => owns f t p r) &&
  f.group.payers.ids.any (fun p => !(owns f t p r))

theorem common_iff (f : File) (t : Moment) (r : Reason) :
    sharedByAll f t r = true ↔ ∀ p ∈ f.group.payers.ids, Own f t p r := by
  simp [sharedByAll,List.all_eq_true,owns_iff]

theorem private_iff (f : File) (t : Moment) (r : Reason) :
    partialScope f t r = true ↔ (∃ p ∈ f.group.payers.ids, Own f t p r) ∧
      (∃ q ∈ f.group.payers.ids, ¬ Own f t q r) := by
  simp [partialScope,List.any_eq_true,← owns_iff]

theorem exclusive (f : File) (t : Moment) (r : Reason) (h : partialScope f t r = true) :
    sharedByAll f t r ≠ true := by
  obtain ⟨q,inGroup,no⟩ := ((private_iff ..).mp h).2
  exact fun yes => no ((common_iff ..).mp yes q inGroup)

open Trials
def named (ps : List Person) : Reason := {someOf with belongs := .parties ps}
theorem names :
    sharedByAll trio now (named [10,11,12]) = true ∧
    partialScope trio now (named [10,11,12]) = false ∧
    partialScope trio now (named [10,10,12,17]) = true ∧
    owns trio now 17 (named [10,10,12,17]) = false ∧
    partialScope trio now (named [17]) = false ∧
    sharedByAll trio now (named [17]) = false ∧
    partialScope trio now (any (.deceit 10 true)) = true ∧
    sharedByAll trio now (any (.deceit 10 true)) = false ∧
    sharedByAll trio now (any (.timeBar true false)) = true := by decide
end Dogma.Plural.Defence
