import Dogma.PaymentBargainTests


set_option autoImplicit false
namespace Dogma.Reserve.PaymentBargain

def debtFacts (r : Report) :=
  (r.income,r.initial,r.noGround,r.explanation)

theorem independent_calculation (x xs t p q) :
    (assess x xs t p).map debtFacts = (assess x xs t q).map debtFacts := by
  unfold assess
  cases Income.answer x xs t .negotiated <;> rfl

namespace Trials
theorem same_fourteen :
    debt missing [paid 6] = some (allBack,due 20,6,14,some (.author,14)) ∧
    debt used = some (residual,due 14,0,14,some (.extension,14)) ∧
    debt moved = some (⟨0,6,0,14,true⟩,due 14,0,14,some (.extension,14)) ∧
    debt used [{paid 6 with what := {(paid 6).what with debt := 78}}] = debt used ∧
    debt used [paid 6] = some (residual,due 14,6,8,some (.extension,8)) := by
  repeat' first | apply And.intro | rfl

theorem receipt_at_cut :
    debt used [paid 6,{paid 8 with time := ⟨10,2⟩}] = debt used [paid 6] ∧
    debt used [paid 6,{paid 8 with time := ⟨10,2⟩}] ⟨10,2⟩ = none ∧
    debt used [paid 6,{paid 8 with uid := 92,time := ⟨10,2⟩}] ⟨10,2⟩ =
      some (residual,due 14,14,0,none) := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Reserve.PaymentBargain
