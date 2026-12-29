import Dogma.RenewalSupplement
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Dogma.Renewal.Supplement.Tests
open Renewal.Trials (cut silent old after lease service bothSign)
def initial : Fields := ⟨5,[1,3]⟩
def written (p : Pact) (x := initial) : Annex :=
  let z : Change := ⟨initial,x⟩
  ⟨p,z,z,z⟩
def duplicate := bothSign old {after with due:=old.due}
def elsewhere := written duplicate {initial with place:=6}
def project := bothSign old {after with kind:=.labour,b:={after.b with object:=.work 14,units:=1}}

theorem location :
    applyTo .broad (written duplicate) cut=false ∧
    applyTo .broad elsewhere cut=true ∧ applyTo .strict elsewhere cut=false ∧
    applyTo .broad {elsewhere with creditor:=(written duplicate).record} cut=false ∧
    applyTo .broad {elsewhere with main:=silent duplicate} cut=false ∧
    applyTo .broad (written duplicate {initial with other:=[1,4]}) cut=true ∧
    applyTo .broad (written duplicate {initial with other:=[1,4]}) ⟨2,0⟩=false ∧
    (positions .broad elsewhere cut).map (fun t => t.b.key)=[8] ∧
    (positions .strict elsewhere cut).map (fun t => t.b.key)=[7] := by
  repeat' first | apply And.intro | rfl

theorem kinds :
    applyTo .strict (written lease) cut=true ∧
    applyTo .strict (written service) cut=true ∧
    applyTo .strict (written project) cut=true ∧
    applyTo .strict (written (silent project)) cut=false ∧
    applyTo .broad (written (silent project)) cut=false ∧
    applyTo .strict (written {project with barred:=true}) cut=false ∧
    applyTo .strict (written {project with unsuitable:=true}) cut=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Renewal.Supplement.Tests
