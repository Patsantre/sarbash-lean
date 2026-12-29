import Dogma.ChattelExceptionForce
import Dogma.ChattelPriceTests
set_option autoImplicit false
namespace Dogma.Redress.Chattel.Price.Authority
open Exchange



theorem refused (e m v f s h r es w t) (ok : AtCourt m v f s h r es w t) (p) :
    (p,some .blocked) ∈ casesAt e m v f s h r es ↔
      e.allows p = true ∧ ¬ Excepted p s.rule ∧ ¬ Enough s t := by
  rw [branches,reduce _ _ _ _ _ _ _ _ _ ok]
  apply and_congr_right
  intro _
  rw [← controls_iff]
  unfold Enough
  cases Batch.exempt (controls p s.rule) <;>
    by_cases z : (t.taken + 1) * s.price.units ≤ t.paid <;> simp [z]

namespace Trials
open Chattel.Trials
open Price.Tests (sale pay add take)
set_option maxRecDepth 15000
set_option maxHeartbeats 6500000
def against : Batch.Rule := {special := some false, agreed := some true}
def reverse : Batch.Rule := {special := some true, agreed := some false}
def caseOf (rule : Batch.Rule) (es : Batch.Entries) (strength := Evidence.unknown)
    (date := When.filing) :=
  casesAt strength date .direct f {sale with rule := rule} .debtor (req a) es

theorem differentGrounds :
    caseOf against [] .yes = [(true,some .blocked)] ∧
    caseOf against [] .no = [(false,some (.grant .creation))] ∧
    caseOf against [] = [(false,some (.grant .creation)),(true,some .blocked)] ∧
    caseOf reverse [] = [(false,some .blocked),(true,some (.grant .creation))] ∧
    caseOf against [] .conflict = [] ∧
    caseOf {agreed := some true} [] =
      [(false,some (.grant .creation)),(true,some (.grant .creation))] ∧
    caseOf {special := some false, agreed := some false} [] =
      [(false,some .blocked),(true,some .blocked)] ∧
    caseOf {} [] = [(false,some .blocked),(true,some .blocked)] := by
  repeat' first | apply And.intro | rfl

theorem oneUnit :
    caseOf against [pay 99] = caseOf against [] ∧
    caseOf against [pay 99,add] = caseOf against [] ∧
    caseOf against [pay 99,add] .unknown .judgment =
      [(false,some (.grant .creation)),(true,some (.grant .creation))] ∧
    caseOf against [pay 100] = caseOf against [pay 99,add] .unknown .judgment ∧
    caseOf against [pay 101] = [(false,none),(true,none)] ∧
    caseOf against [pay 100,take] = [(false,some .delivered),(true,some .delivered)] ∧
    caseOf against [{pay 100 with deal := 5}] = [(false,none),(true,none)] := by
  repeat' first | apply And.intro | rfl

theorem witness :
    AtCourt .filing .direct f {sale with rule := against} .debtor (req a) [pay 99]
      .creation ⟨0,99⟩ ∧
    ¬ Enough {sale with rule := against} ⟨0,99⟩ := by
  have ok := (grant_iff .filing .direct f (choose false {sale with rule := against})
    .debtor (req a) [pay 99] .creation).mp rfl
  obtain ⟨g,u,j,h,all,⟨t,c,k,l,_⟩,w⟩ := ok
  change some ⟨9,2⟩ = some u at j
  cases Option.some.inj j
  have e : Batch.totals (terms sale) [pay 99] ⟨9,2⟩ = some t :=
    (Batch.totals_iff ..).mpr ⟨c,k,l⟩
  have val : t = (⟨0,99⟩ : Batch.Totals) := Option.some.inj e.symm
  subst t
  exact ⟨⟨g,_,j,h,all,c,k,l,w⟩,by unfold Enough; decide⟩
end Trials

end Dogma.Redress.Chattel.Price.Authority
