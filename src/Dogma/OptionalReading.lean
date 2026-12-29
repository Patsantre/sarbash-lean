import Dogma.Contractor
import Dogma.ReplacementDemand
set_option autoImplicit false
namespace Dogma.Optional
open Alternative

def decision (r : Time.Rule) (x : Text) (z : Pair) (t : Moment) (h : Time.History) :=
  if scope x z=.applicable then some (Time.reply r x.terms z t h) else none

theorem decision_iff (r x z t h y) :
    decision r x z t h=some y ↔
      classify x=.optional z ∧ z.backup.mode=.doAct ∧ Time.reply r x.terms z t h=y := by
  by_cases k : scope x z=.applicable <;> simp [decision,k,←and_assoc,←scope_iff]

theorem noReturn (r x z t h b) (link : h.tender=some b) (done : complete x z t b=some true) :
    decision r x z t h≠some .demand := by
  intro p
  obtain ⟨s,k,g⟩ := (decision_iff ..).mp p
  have d := (scope_iff ..).mpr ⟨s,k⟩
  simp [complete,d] at done
  exact Time.noDouble r x.terms z t h b link done g

theorem sender (x z t b) (h : obliged x z t b=some true) :
    x.evaluated=.hierarchy z ∧ z.authorized=x.terms.d ∧
    b.start.what.actor=x.terms.d ∧ b.start.what.actor≠x.terms.k := by
  obtain ⟨c,_,p,d⟩ := (owesReplacement ..).mp h
  obtain ⟨m,k,n⟩ := debtor_alone _ _ _ _ ((must_accept ..).mpr ⟨p,d⟩)
  exact ⟨((optional_iff ..).mp c).1,k,m,n⟩

namespace Examples
def opposite : Pair := ⟨work,sum,10⟩
def switched := {optional with evaluated:=.hierarchy opposite}
def time : Moment := ⟨12,4⟩
def actual := Time.tenderAt 8 3 true
def payment : Tender := ⟨Time.start 8 3 sum,⟨3,17,⟨12,2⟩,⟨17,10,20,.money 1,100⟩⟩,true,
  some ⟨4,17,⟨12,3⟩,⟨17,20,10,sum,some 3⟩⟩⟩
def unpaid := {actual with acceptance:=none}
def negative : Pair := ⟨sum,refrain,10⟩
def silence : Text := ⟨{terms with acts:=[sum,refrain]},.hierarchy negative,false⟩

theorem readings :
    fits terms opposite=true ∧ completedOn terms opposite time payment=true ∧
    scope optional opposite=.otherClause ∧ complete optional opposite time payment=none ∧
    complete optional clause time payment=some false ∧
    menu time optional sum=some true ∧ menu time optional work=some false ∧
    complete switched opposite time payment=some true ∧
    complete optional clause time actual=some true ∧
    complete optional clause time unpaid=some false ∧ obliged optional clause time unpaid=some true ∧
    obliged optional clause time {actual with start:={actual.start with what:={actual.start.what with actor:=20}}}=some false ∧
    scope alternative clause=.otherRegime ∧
    scope {optional with evaluated:=.incomplete} clause=.unexamined ∧
    scope {optional with evaluated:=.inconsistent} clause=.inconsistent ∧
    classify silence=.optional negative ∧ scope silence negative=.abstention ∧
    obliged silence negative time actual=none ∧ complete silence negative time actual=none ∧
    decision .deadline optional opposite time Time.blank=none ∧
    decision .deadline optional clause time (Contractor.history actual)=some .replacementDone ∧
    decision .deadline switched opposite time (Contractor.history payment)=some .replacementDone := by
  repeat' first | apply And.intro | rfl
end Examples
end Dogma.Optional
