import Dogma.GuaranteeMaturity
import Dogma.GuaranteeRealPause


set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Scrutiny
open Maturity (File inquiry docket)
open Review (point)
def arrives (x : File) := point ((Review.arrived x.request).getD x.request.main.sent)

def known (x : File) :=
  let f := x.request
  let d := x.copy.sent
  let g := d.text
  x.copy.laterDay.isNone && Reliance.readable x.copy (point f.main.sent) &&
    g.issued.through (point f.main.sent) && g.quantity==.fixed x.face &&
    decide (0<x.face) && Unified.monetary g.object &&
    f.main.guarantee==g.id && f.main.toParty==g.parties.guarantor &&
    f.additions.isEmpty && Call.Bundle.known f && (Review.arrived f).isSome &&
    (point f.main.sent).through (arrives x) &&
    EventKeys.distinct (d.filing.required.map (·.kind)) &&
    f.main.annexes.all (fun a => Review.uniquePaper (inquiry x) f .demand a.kind)

def proper (x : File) :=
  let f := x.request
  let g := x.copy.sent.text
  f.main.fromParty==g.parties.named && x.linked==g.secured && f.subject==g.object &&
    Call.written f && f.ground==g.trigger && Call.mentions f &&
    x.copy.sent.filing.channels.all (fun cs => decide (f.main.channel ∈ cs)) &&
    decide (0<f.requested) && decide (f.requested≤x.face)

theorem proper_iff (x) : proper x=true ↔
    let f := x.request
    let g := x.copy.sent.text
    f.main.fromParty=g.parties.named ∧ x.linked=g.secured ∧ f.subject=g.object ∧
    (f.form=.signedPaper ∨ f.form=.authenticatedElectronic) ∧ f.ground=g.trigger ∧
    (f.ground ∈ f.bodyStates ∨ ∃ a ∈ f.main.annexes, f.ground ∈ a.stated) ∧
    (∀ cs, x.copy.sent.filing.channels=some cs → f.main.channel ∈ cs) ∧
    0<f.requested ∧ f.requested≤x.face := by
  cases h : x.copy.sent.filing.channels <;>
    simp [proper,Call.written,Call.mentions,h,Option.all,List.any_eq_true,and_assoc]

def attached (x : File) :=
  x.copy.sent.filing.required.all (fun r => x.request.main.annexes.any
    (fun a => Call.appears a r)) && Unified.fullFile (inquiry x) x.request

theorem attached_iff (x) : attached x=true ↔
    (∀ r ∈ x.copy.sent.filing.required, ∃ a ∈ x.request.main.annexes, Call.appears a r=true) ∧
    Unified.fullFile (inquiry x) x.request=true := by
  simp [attached,List.all_eq_true,List.any_eq_true]

def issues (x : File) : Defects :=
  let m := (inquiry x).filed
  ⟨!proper x,!attached x,
    ⟨x.copy.sent.text.last,x.copy.sent.filing.lastOrdinal.getD m.withinDay⟩,point m⟩
theorem time (x) : why (issues x) .late=true ↔
    ¬ Call.By x.copy.sent.filing x.copy.sent.text.last (inquiry x).filed := by
  cases h : x.copy.sent.filing.lastOrdinal <;>
    simp [why,issues,Moment.before_iff,point,Call.By,h] <;> omega

def reasons (x : File) := if known x then some (refusal (issues x)) else none
theorem named (x r) : (reasons x).any (fun rs => decide (r ∈ rs))=true ↔
    known x=true ∧ match r with
    | .request => proper x=false
    | .annex => attached x=false
    | .late => ¬ Call.By x.copy.sent.filing x.copy.sent.text.last (inquiry x).filed := by
  cases r <;> cases h : known x <;> simp [reasons,h,Option.any,cause,time] <;> simp [why,issues]

theorem mandatory (d v) : mustRefuse d v=true ↔ v=.command ∧ ∃ r, r ∈ refusal d := by
  cases e : refusal d <;> simp [mustRefuse,e,List.isEmpty]
  exact fun _ => ⟨_,.inl rfl⟩
end Dogma.Guarantee.Pause.Scrutiny
