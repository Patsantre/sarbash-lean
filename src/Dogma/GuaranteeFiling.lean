import Dogma.GuaranteeDispatch



set_option autoImplicit false
namespace Dogma.Guarantee.Call
open Obligations.IndependentGuarantee Presentation
abbrev Request := Filing Key Person
abbrev Letter := Packet Key Person
abbrev Annexure := Annex Key
abbrev Rule := Policy Key

def appears (d : Annexure) (r : Requirement Key) :=
  d.kind==r.kind && r.forms.all (fun forms => decide (d.form ∈ forms)) && d.conforms==some true
def mentions (f : Request) :=
  decide (f.ground ∈ f.bodyStates) || f.main.annexes.any (fun a => decide (f.ground ∈ a.stated))
def written (f : Request) := f.form==Form.signedPaper || f.form==Form.authenticatedElectronic
def paperwork (g : Undertaking) (p : Rule) (f : Request) :=
  f.main.guarantee==g.id && f.main.fromParty==g.parties.named && f.main.toParty==g.parties.guarantor &&
  written f && g.trigger==f.ground && mentions f &&
  p.required.all (fun r => f.main.annexes.any (fun a => appears a r))

theorem form_iff (g p f) : paperwork g p f=true ↔
    f.main.guarantee=g.id ∧ f.main.fromParty=g.parties.named ∧ f.main.toParty=g.parties.guarantor ∧
    (f.form=.signedPaper ∨ f.form=.authenticatedElectronic) ∧ g.trigger=f.ground ∧
    (f.ground ∈ f.bodyStates ∨ ∃ a ∈ f.main.annexes, f.ground ∈ a.stated) ∧
    ∀ r ∈ p.required, ∃ a ∈ f.main.annexes, a.kind=r.kind ∧
      (∀ xs, r.forms=some xs → a.form ∈ xs) ∧ a.conforms=some true := by
  have q (r : Requirement Key) (a : Annexure) : appears a r=true ↔
      a.kind=r.kind ∧ (∀ xs, r.forms=some xs → a.form ∈ xs) ∧ a.conforms=some true := by
    cases h : r.forms <;> simp [appears,h,Option.all,and_assoc]
  simp [paperwork,written,mentions,List.all_eq_true,List.any_eq_true,q,and_assoc]

inductive Cause where | defaulted | defective | another (risk : Key) deriving DecidableEq
structure Event where
  trigger : Key
  cause : Cause
  occurred : Option Bool
def views (g : Undertaking) (p : Rule) (f : Request) (e : Event) :=
  (paperwork g p f,if g.trigger=e.trigger then e.occurred else none)
theorem distinct_questions (g p f a b) : (views g p f a).1 = (views g p f b).1 := rfl

def sheet : Letter :=
  {guarantee:=5,demand:=8,fromParty:=1,toParty:=3,channel:=.post,sent:=⟨9,1⟩,delivery:=.received ⟨11,1⟩}
def file : Request := {main:=sheet,form:=.signedPaper,subject:=.money 1,requested:=100,ground:=14,bodyStates:=[14]}
def act : Annexure := ⟨7,.original,some true,[]⟩
def explanation : Annexure := ⟨8,.copy,some true,[14]⟩
def amended : Request := {file with bodyStates:=[],main:={sheet with annexes:=[act,explanation]}}
def prescribed : Rule := {required:=[⟨7,some [.original]⟩]}
def attach (a : Annexure) := {file with main:={sheet with annexes:=[a]}}
def checked := paperwork bank prescribed
theorem example_cases :
    views bank {} file ⟨14,.defaulted,none⟩=(true,none) ∧
    views bank {} file ⟨14,.another 9,some false⟩=(true,some false) ∧
    views bank {} {file with bodyStates:=[]} ⟨14,.defective,some true⟩=(false,some true) ∧
    checked file=false ∧ checked amended=true ∧
    checked (attach {act with form:=.copy})=false ∧
    checked (attach {act with conforms:=some false})=false ∧
    checked {amended with form:=.oral}=false ∧
    checked {amended with main:={amended.main with fromParty:=7}}=false ∧
    checked {amended with main:={amended.main with toParty:=7}}=false ∧
    checked {amended with main:={amended.main with guarantee:=7}}=false ∧
    checked {amended with ground:=13,bodyStates:=[13]}=false := by
  repeat' first | apply And.intro | rfl

def extra : Letter := {sheet with sent:=⟨13,2⟩,delivery:=.received ⟨14,1⟩,annexes:=[explanation]}
def filed (paper grounds : Nat) (supp : Letter) : Request :=
  {file with main:={sheet with annexes:=if paper=1 then [act] else []},bodyStates:=if grounds=1 then [14] else [],additions:=[supp]}
def inspect (f : Request) (s : Supplements) :=
  f.inspect {prescribed with supplements:=s} (.endOfDay 14)
theorem material :
    inspect (filed 0 0 extra) .together=.ok (.defective .ground) ∧
    inspect (filed 0 0 extra) .linked=.ok (.defective (.missing 7)) ∧
    inspect (filed 0 0 extra) .unresolved=.ok (.defective (.missing 7)) ∧
    inspect (filed 1 0 extra) .unresolved=.error .supplementScope ∧
    inspect (filed 1 0 {extra with demand:=9}) .linked=.ok (.defective .ground) ∧
    inspect (attach {act with conforms:=none}) .linked=.error .inventory ∧
    inspect (filed 1 0 extra) .linked=.ok (.assembled ⟨⟨13,2⟩,.atTime ⟨14,1⟩⟩) := by
  repeat' first | apply And.intro | rfl
def prior (paper grounds links : Nat) : Option (List Nat) :=
  match inspect (filed paper grounds extra)
      (if links=0 then .together else if links=1 then .linked else .unresolved) with
  | .ok (.defective (.missing 7)) => some [2,0]
  | .ok (.defective .ground) => some [3,0]
  | .ok (.assembled _) => some [1,1]
  | .error .supplementScope => some [4,0]
  | _ => none
end Dogma.Guarantee.Call
