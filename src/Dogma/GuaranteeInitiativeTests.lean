import Dogma.GuaranteeInitiative
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Guarantee.Main.Initiative.Trial
open Cases
def record : Course := {caseOf 40 with cut:=⟨2,6⟩}
def motion : Item Motion := ⟨16,7,⟨2,5⟩,action⟩
def charge : Item Outlay := ⟨15,7,⟨2,4⟩,⟨16,2,.money 1,true,6⟩⟩

theorem afterPayment :
    belongs record=true ∧ reimbursed record=true ∧
    start record motion=true ∧ spent record motion charge=true ∧
    test record motion none Cases.fee 30=none ∧
    test record motion (some terms) Cases.fee 30=some ⟨60,30,10,3⟩ ∧
    test record motion (some terms) Cases.fee 41=none ∧
    start (caseOf 40) motion=false ∧
    belongs (caseOf 40)=true ∧
    start record {motion with time:=⟨2,2⟩}=false ∧
    start record {motion with what:={action with respondent:=3}}=false ∧
    start record {motion with uid:=12}=false := by
  repeat' first | apply And.intro | rfl

theorem fees :
    spent record motion {charge with what:={charge.what with byWhom:=1}}=false ∧
    spent record motion {charge with what:={charge.what with paid:=false}}=false ∧
    spent record motion {charge with what:={charge.what with motion:=17}}=false ∧
    spent record motion {charge with what:={charge.what with asset:=.money 2}}=false ∧
    spent record motion {charge with time:=⟨2,6⟩}=false ∧
    spent record motion {charge with uid:=11}=false ∧
    spent record motion {charge with time:=⟨2,5⟩}=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Main.Initiative.Trial
