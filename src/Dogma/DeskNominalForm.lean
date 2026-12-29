import Dogma.DeskNominal
set_option autoImplicit false
namespace Dogma.Guarantee.Desk.Required.Expression
open Call.Bundle (Fits)
open Call.Bundle.Revision (check Closed)
def inspect (x : Case) (s : Style) : Check :=
  if resolved x then
    allKnown [some ((main x).fromParty==(plan x s).claimant),
      some (!(plan x s).written || Call.written (request x)),
      check (policy x).required (papers x)]
  else none

theorem written (x) : inspect x .quoted=some true ↔
    resolved x=true ∧ (main x).fromParty=(doc x).parties.named ∧
    Call.written (request x)=true ∧
    ∀ ys, Closed (papers x) ys → Fits (policy x).required ys := by
  cases r : resolved x <;>
    simp [inspect,r,passes,plan,need,doc,Call.Bundle.Revision.yes,and_assoc]

theorem absent (x) : inspect x .quoted=some false ↔
    resolved x=true ∧ ((main x).fromParty≠(doc x).parties.named ∨
      Call.written (request x)=false ∨
      ∀ ys, Closed (papers x) ys → ¬ Fits (policy x).required ys) := by
  cases r : resolved x <;>
    simp [inspect,r,fails,plan,need,doc,eq_comm (a:=some false),Call.Bundle.Revision.no]

theorem advice (x) : inspect x .advice=some true ↔
    resolved x=true ∧ (main x).fromParty=(doc x).parties.named ∧
    ∀ ys, Closed (papers x) ys → Fits (policy x).required ys := by
  cases r : resolved x <;>
    simp [inspect,r,passes,plan,need,doc,Call.Bundle.Revision.yes,and_assoc]


def answer (x : Case) (k : When) (f : Feed) (s : Style) :=
  if entry x k f then inspect x s else none

theorem pass (x k f) : answer x k f .quoted=some true ↔
    (Desk.entry x=true ∨ (scope x=true ∧ agreed x k f=true)) ∧
    resolved x=true ∧ (main x).fromParty=(doc x).parties.named ∧
    Call.written (request x)=true ∧
    ∀ ys, Closed (papers x) ys → Fits (policy x).required ys := by
  rw [← route, ← written]; cases h : entry x k f <;> simp [answer,h]

theorem reject (x k f) : answer x k f .quoted=some false ↔
    (Desk.entry x=true ∨ (scope x=true ∧ agreed x k f=true)) ∧
    resolved x=true ∧ ((main x).fromParty≠(doc x).parties.named ∨
      Call.written (request x)=false ∨
      ∀ ys, Closed (papers x) ys → ¬ Fits (policy x).required ys) := by
  rw [← route, ← absent]; cases h : entry x k f <;> simp [answer,h]

theorem old (x k f s) (h : (doc x).quantity=.fixed x.file.face) :
    answer x k f s=Required.form x s := by
  unfold answer
  rw [unchanged x k f h]
  cases e : Desk.entry x <;> simp [inspect,Required.form,e]

theorem sameForm (x y s)
    (a : resolved x=resolved y) (b : (main x).fromParty=(main y).fromParty)
    (c : plan x s=plan y s) (d : Call.written (request x)=Call.written (request y))
    (e : (policy x).required=(policy y).required) (r : papers x=papers y) :
    inspect x s=inspect y s := by simp only [inspect,a,b,c,d,e,r]
end Dogma.Guarantee.Desk.Required.Expression
