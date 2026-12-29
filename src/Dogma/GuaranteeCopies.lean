import Dogma.GuaranteeBundle
import Dogma.GuaranteeReliance
set_option autoImplicit false
namespace Dogma.Guarantee.Call.Bundle
open Review (submitted point arrived)
open Reliance (Delivery result)

def known (f : Request) :=
  f.main.inventoryKnown && f.main.annexes.all (fun a => a.conforms.isSome)
def time (p : Rule) (f : Request) :=
  chosen p f.main.sent ((arrived f).getD f.main.sent)

def ready (d : Reliance.Delivery) (f : Request) (n : Nat) :=
  let p := d.sent.filing
  let g := d.sent.text
  known f && submitted g p f (time p f) &&
    result d (point f.main.sent) silent==some (.nominal n) &&
    f.subject==g.object && decide (0<f.requested) && decide (f.requested≤n)

def report (d : Reliance.Delivery) (f : Request) (n : Nat) :=
  let p := d.sent.filing
  let g := d.sent.text
  if ready d f n then
    some (paperwork g p f,paperwork g p f && covers p.required f.main.annexes,
      paperwork g p {f with form:=.signedPaper})
  else none

theorem ready_iff (d f n) : ready d f n=true ↔
    f.main.inventoryKnown=true ∧ (∀ a ∈ f.main.annexes, a.conforms.isSome=true) ∧
    submitted d.sent.text d.sent.filing f (time d.sent.filing f)=true ∧
    result d (point f.main.sent) silent=some (.nominal n) ∧
    f.subject=d.sent.text.object ∧ 0<f.requested ∧ f.requested≤n := by
  simp [ready,known,List.all_eq_true,and_assoc]

theorem complete (d f n a b c) :
    report d f n=some (a,b,c) ↔ ready d f n=true ∧
    a=paperwork d.sent.text d.sent.filing f ∧
    (b=true ↔ a=true ∧ Fits d.sent.filing.required f.main.annexes) ∧
    paperwork d.sent.text d.sent.filing {f with form:=.signedPaper}=c := by
  cases i : ready d f n
  · simp [report,i]
  · cases j : paperwork d.sent.text d.sent.filing f <;> cases a <;> cases b <;>
      simp [report,i,j,←covers_iff]

theorem enough (d f n a c) (h : report d f n=some (a,true,c)) :
    a=true ∧ d.sent.filing.required.length≤f.main.annexes.length := by
  obtain ⟨_,_,u,_⟩ := (complete ..).mp h
  obtain ⟨v,k⟩ := u.mp rfl
  exact ⟨v,count _ _ k⟩
end Dogma.Guarantee.Call.Bundle
