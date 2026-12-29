import Dogma.ExtraOfferTests

set_option autoImplicit false
namespace Dogma.Foreign.PartialDefence.Before.ExtraOffer




theorem fixedClaims {v m a o s z v' m' o' s' z'}
    (u : run v m a o s=some z) (w : run v' m' a o' s'=some z') :
    (∀ d, d ∈ z.book.demands ↔ d ∈ z'.book.demands) ∧
    (∀ e, e ∈ z.book.learned ↔ e ∈ z'.book.learned) := by
  obtain ⟨_,_,_,x⟩ := (run_iff ..).mp u
  obtain ⟨_,_,_,y⟩ := (run_iff ..).mp w
  exact ⟨fun d => (x.claims d).trans (y.claims d).symm,
    fun e => (x.letters e).trans (y.letters e).symm⟩

theorem noNewDebtor {v m a o s z} (u : run v m a o s=some z)
    (without : ¬∃ p, a.contract=some p ∧ Independent a p) :
    ∀ d ∈ z.book.demands, d.against ≠ a.third := by
  intro d r k
  obtain ⟨p,e,h,_⟩ := (third (projected u) d).mp ⟨r,k⟩
  exact without ⟨p,e,h⟩

open Tests
theorem contrast :
    ∃ z z', run .listed .reserve now (some over) plain=some z ∧
      run .listed .reserve now (some over) both=some z' ∧
      z.inDelay=0 ∧ z'.inDelay=100 ∧ z.proposal=z'.proposal ∧
      z.book.demands=z'.book.demands ∧ z.book.learned=z'.book.learned ∧
      z'.excessOffered=1 ∧ z'.rejectedDue=true := by
  refine ⟨_,_,rfl,rfl,?_⟩
  repeat' first | apply And.intro | rfl

end Dogma.Foreign.PartialDefence.Before.ExtraOffer
