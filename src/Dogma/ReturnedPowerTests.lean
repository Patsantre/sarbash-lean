import Dogma.ReturnedPower
import Dogma.ElectionClockCases
set_option autoImplicit false
namespace Dogma.Alternative.Returned

def third := contract (.outsider 30)
def byThird (k : Nat) : Event := ⟨1,17,⟨8,k⟩,⟨17,30,cookies 8,.oral 10 true⟩⟩
def late (k : Nat) := result {} third cut [byThird k,hand 2 7 8 5]
def name7 (e : Event) := result {} bake cut [e]

theorem contrast :
    maySelect {} third ⟨8,3⟩ [] 30 (cookies 7)=true ∧
    maySelect {} third ⟨8,3⟩ [] 10 (cookies 7)=false ∧
    maySelect {} third ⟨8,4⟩ [] 10 (cookies 7)=true ∧
    maySelect {} third ⟨8,4⟩ [] 10 (cookies 8)=true ∧
    maySelect {} third ⟨8,4⟩ [byThird 3] 10 (cookies 7)=false ∧
    late 3=some (.claim (owes third (cookies 8))) ∧ late 4=some .discharged ∧
    result {} third cut [act7 4]=some (.selectOne 10) ∧
    result {after:=.expression} third cut [act7 4]=some (.claim (owes third (cookies 7))) ∧
    result {} third cut [oral 1 11 20 (cookies 7) 8 4]=some (.selectOne 10) ∧
    result {} third cut [supply third (cookies 7) ⟨8,4⟩ 1]=some .discharged ∧
    result {} (contract .creditor) cut [supply (contract .creditor) (cookies 8) ⟨8,4⟩ 1]=
      some .discharged ∧
    name7 (act7 3)=some (.claim (owes bake (cookies 7))) ∧
    name7 (packet 3)=some (.claim (owes bake (cookies 7))) ∧
    name7 (hand 1 7 8 3)=some .discharged ∧
    name7 (hand 1 9 8 3)=some (.selectOne 20) ∧
    name7 {hand 1 7 8 3 with what:={ (hand 1 7 8 3).what with actor:=11 }}=some (.selectOne 20) := by
  repeat' first | apply And.intro | rfl

theorem noDate (v : View) (a t) (ok : Admissible a) (start : a.fromTime.through t=true) :
    result v a t []=some (.selectOne (beforeChoice v.reading a t)) := by
  simp [result,state,(suitable_iff _).mpr ok,start,Trace.ordered]

end Dogma.Alternative.Returned
