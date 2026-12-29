import Dogma.OptionalLeaf
set_option autoImplicit false
namespace Dogma.Guarantee.Desk.Required
open Call.Bundle (Fits)
open Call.Bundle.Revision (check Closed)
def form (x : Case) (s : Style) : Check :=
  if entry x && resolved x then
    allKnown [some ((main x).fromParty==(plan x s).claimant),
      some (!(plan x s).written || Call.written (request x)),
      check (policy x).required (papers x)]
  else none

theorem written (x) : form x .quoted=some true ↔
    entry x=true ∧ resolved x=true ∧ (main x).fromParty=(doc x).parties.named ∧
    Call.written (request x)=true ∧
    ∀ ys, Closed (papers x) ys → Fits (policy x).required ys := by
  cases e : entry x <;> cases r : resolved x <;>
    simp [form,e,r,passes,plan,need,doc,Call.Bundle.Revision.yes,and_assoc]

theorem absent (x) : form x .quoted=some false ↔
    entry x=true ∧ resolved x=true ∧ ((main x).fromParty≠(doc x).parties.named ∨
      Call.written (request x)=false ∨
      ∀ ys, Closed (papers x) ys → ¬ Fits (policy x).required ys) := by
  cases e : entry x <;> cases r : resolved x <;>
    simp [form,e,r,fails,plan,need,doc,eq_comm (a:=some false),Call.Bundle.Revision.no]

theorem advice (x) : form x .advice=some true ↔
    entry x=true ∧ resolved x=true ∧ (main x).fromParty=(doc x).parties.named ∧
    ∀ ys, Closed (papers x) ys → Fits (policy x).required ys := by
  cases e : entry x <;> cases r : resolved x <;>
    simp [form,e,r,passes,plan,need,doc,Call.Bundle.Revision.yes,and_assoc]

theorem unchanged (x s) (p : (papers x).all (fun a => a.conforms.isSome)=true) :
    form x s=obey x s := by
  simp only [form,obey,covered,p,if_true,Call.Bundle.Revision.old _ _ p,fit]

theorem truth (x s q) : form (changeTruth x q) s=form x s := rfl
end Dogma.Guarantee.Desk.Required
