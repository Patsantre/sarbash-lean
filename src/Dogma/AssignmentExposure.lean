import Dogma.AssignmentPostingTests
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 24000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Dates



def history (v : Policy) (c : Verified.Controls) (f : File) (cut : Moment)
    (r : Liability) (xs : List Accepted) (ok : Bool) (ts : List Moment) :=
  ts.map (fun t => (t,exposure v c f t cut r xs ok))

theorem dated (v c f cut r xs ok ts t) :
    (t,Except.ok Evidence.yes) ∈ history v c f cut r xs ok ts ↔
      t ∈ ts ∧ (∃ n s z, Verified.report {v with scope:=.contract} c f n t cut =
           .ok (.posted s z)) ∧ (r=.general ∨ ¬(ok=true ∧ named f ∈ xs.map normalize)) := by
  rw [←riskAt]
  simp only [history,List.mem_map,Prod.mk.injEq]
  exact ⟨fun ⟨_,a,rfl,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨_,a,rfl,b⟩⟩

theorem retained (v c f cut r xs ok ts us t)
    (earlier : (t,Except.ok Evidence.yes) ∈ history v c f cut r xs ok ts) :
    (t,Except.ok Evidence.yes) ∈ history v c f cut r xs ok (ts ++ us) := by
  simp only [history,List.map_append,Joint.append]
  exact Or.inl earlier

open Forms Sample Trials
def ends := {prepay with counter:={prepay.counter with expiry:=some (day 20)}}
def compare (r : Liability) (xs : List Accepted) :=
  history {} {} ends (day 21) r xs true [day 20,day 21]

theorem later :
    compare .general [] = [(day 20,.ok .yes),(day 21,.ok .no)] ∧
    compare .accepted [fullRights ends] = [(day 20,.ok .no),(day 21,.ok .no)] ∧
    compare .accepted [fullRights differentDeal] = [(day 20,.ok .yes),(day 21,.ok .no)] ∧
    history {} {} ends (day 20) .general [] true [day 21]=[(day 21,.error .later)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Triangle.ByAssignment.Current.Dates
