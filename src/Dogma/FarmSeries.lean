import Dogma.FarmMandateTests
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Plural.Farm.Mandate
open Choice (father)
theorem localMaximum :
    ⟨[⟨hand 80,10,70,0⟩,⟨father 20,20,0,0⟩],⟨0,0⟩⟩ ∈ atFive [hand 80,father 20] ∧
    ⟨[⟨hand 80,30,50,0⟩,⟨father 20,0,0,20⟩],⟨0,20⟩⟩ ∈ atFive [hand 80,father 20] ∧
    (atFive [hand 80,father 20]).all (fun b => b.unpaid.father==0 &&
      b.unpaid.son==spent Use.extra b.entries && decide (b.unpaid.son≤20))=true := by decide

theorem allRemain (b : AccountBook) (h : b ∈ atFive [hand 80,father 20]) :
    b.unpaid.father=0 ∧ b.unpaid.son=spent Use.extra b.entries ∧ b.unpaid.son≤20 := by
  have u := List.all_eq_true.mp localMaximum.2.2 b h
  simpa [and_assoc] using u
end Dogma.Plural.Farm.Mandate
