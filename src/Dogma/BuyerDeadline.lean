import Dogma.BuyerChoice
set_option autoImplicit false
namespace Dogma.Alternative.Buyer

theorem period (f xs t d n) :
    choose f .defective xs t=some (.remove d n) ↔
      Trace.Admissible f.invoices ∧ (∀ x ∈ xs, ∀ y ∈ f.invoices, x.uid≠y.uid) ∧
      ∃ x, Well remedies t xs ∧ Decisive {} remedies t xs x ∧ x.what.actor=remedies.k ∧ x.what.act=fixDefect ∧
        x.time.earlier d=true ∧ d=f.reasonableBy ∧ n=0 := by
  rw [remedy_iff _ _ _ _ (by simp)]
  simp only [cases_iff,Action.remove.injEq]
  simp
  intro _ _ _
  by_cases h : d=f.reasonableBy <;> simp [h]

def checkAt (x : Event) := choose (sample 10) .defective [x] ⟨29,1⟩
def writing (d : Nat) := letter 1 20 10 fixDefect ⟨9,1⟩ (some ⟨d,0⟩)
theorem moments :
    checkAt (oral 1 20 10 fixDefect 29 1)=none ∧
    checkAt (oral 1 20 10 fixDefect 25 0)=none ∧
    checkAt (oral 1 20 10 fixDefect 24 9)=some (.remove ⟨25,0⟩ 0) ∧
    checkAt later=some (.remove ⟨25,0⟩ 0) ∧
    checkAt (writing 24)=some (.remove ⟨25,0⟩ 0) ∧ checkAt (writing 26)=none ∧
    checkAt (oral 1 20 10 lower 29 1)=some (.price 15) ∧
    checkAt (oral 1 20 10 refund 29 1)=some (.expenses 10) ∧
    choose {sample 10 with reasonableBy:=⟨30,0⟩} .defective
      [oral 1 20 10 fixDefect 29 1] ⟨29,1⟩=some (.remove ⟨30,0⟩ 0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Alternative.Buyer
