import Dogma.LenityTrials
set_option autoImplicit false
namespace Dogma.Forfeit.Court
theorem toZero (v m e) :
    (∃ n ∈ orders v .allowZero m e, n<m.amount) ↔ Can v m e ∧ 0<m.amount := by
  constructor
  · rintro ⟨n,z,h⟩
    rcases (orders_iff ..).mp z with rfl|⟨c,_⟩
    · omega
    exact ⟨c,by omega⟩
  rintro ⟨c,p⟩
  exact ⟨0,(orders_iff ..).mpr (.inr ⟨c,p,.inl rfl⟩),p⟩

theorem possibleReduction (v u m e) :
    (∃ n ∈ orders v u m e, n<m.amount) ↔
    Can v m e ∧ (if u=Minimum.allowZero then 0 else 1)<m.amount := by
  cases u
  · exact smaller ..
  exact toZero ..

namespace Trials
theorem nothingLess :
    power text {firm with amount:=0} yes=true ∧
    orders text .allowZero {firm with amount:=0} yes=[0] ∧
    orders text .preserve {firm with amount:=1} yes=[1] ∧
    orders text .allowZero {firm with amount:=1} yes=[1,0] ∧
    orders text .allowZero {firm with amount:=1} no=[1] := by
  decide
end Trials
end Dogma.Forfeit.Court
