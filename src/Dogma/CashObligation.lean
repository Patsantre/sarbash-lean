import Dogma.ForeignTender
set_option autoImplicit false
namespace Dogma.Foreign


def cashBond (b : Bond) := b.conduct==.doAct && money b.object

theorem cashBond_iff (b : Bond) :
    cashBond b=true ↔ b.conduct=.doAct ∧ ∃ k, b.object=.money k := by
  simp [cashBond,money_iff]

theorem noAbstention (b : Bond) (h : b.conduct=.abstain) : cashBond b=false := by
  simp [cashBond,h]

end Dogma.Foreign
