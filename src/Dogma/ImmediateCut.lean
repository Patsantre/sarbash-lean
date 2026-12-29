import Dogma.ImmediateDocket
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated

def stampOf (d : Integrated.Document) := Moment.mk d.filing.day d.filing.order

def placed (s : Packet) (t : Moment) :=
  t.through s.asOf &&
    (known s.asOf s.mail).all fun m =>
      m.sent.time != t && (arrival s.asOf m).all fun a => a.time != t

def Separate (s : Packet) (t : Moment) :=
  t.through s.asOf=true ∧
  ∀ m ∈ s.mail, recorded s.asOf m=true → ∀ v a, act s.asOf m v=some a → a.time≠t

theorem placed_iff (s t) : placed s t=true ↔ Separate s t := by
  simp only [placed,Separate,known,Bool.and_eq_true,List.all_eq_true,List.mem_filter,
    bne_iff_ne]
  apply and_congr_right;intro _
  constructor
  · intro f m h e v a found
    obtain ⟨x,y⟩ := f m ⟨h,e⟩
    cases v with
    | dispatch =>
      change some m.sent=some a at found
      cases found;exact x
    | delivery =>
      change arrival s.asOf m=some a at found
      simpa [found,Option.all] using y
  intro f m h
  have k := f m h.1 h.2
  refine ⟨k .dispatch _ rfl,?_⟩
  cases h : arrival s.asOf m with
  | none => rfl
  | some a => simpa [Option.all] using k .delivery a h

def dated {α : Type} (cut : Moment) (o : Option (E.Dated α)) :=
  o.all fun q => (Moment.mk q.day q.order).through cut

def byDate (cut : Moment) (t : Obligations.Surety.Moment) :=
  (Moment.mk t.day t.withinDay).through cut

def setoff (cut : Moment) (f : Notice.File) (e : Event) :=
  match e.fact with
  | .offsetApplied .. =>
    ((f.ref e.id).bind f.statements).all fun x : B.Statement =>
      byDate cut x.known && x.received.all (byDate cut) &&
        (f.titles x.title).all fun y : B.Title => byDate cut y.available
  | _ => true



def material (i : Integrated.Request) (cut : Moment) (e : Event) :=
  let b := i.base
  let m := b.facts.maturity e.id
  dated cut (b.facts.grounds e.id) && dated cut (b.awareness e.id) &&
    dated cut (m .repeatRegress) && dated cut (m .refund) &&
    setoff cut b.offsets e

def simultaneous (i : Integrated.Request) (s : Packet) :=
  let b := i.base
  b.story.raw.asOf==s.asOf.day && b.story.through.all (fun day => day==s.asOf.day) &&
    b.story.raw.events.all (fun e => placed s (atEvent e) && material i s.asOf e) &&
    i.documents.all (fun d => placed s (stampOf d)) &&
    i.payouts.all (fun p => placed s (atEvent p.event)) &&
    b.offers.all (fun o => dated s.asOf (b.facts.maturity o.source o.path)) &&
    b.story.rules.reimbursements.all (fun r => dated s.asOf (b.facts.maturity r.source r.path))

def OneCut (i : Integrated.Request) (s : Packet) :=
  i.base.story.raw.asOf=s.asOf.day ∧
  (∀ d, i.base.story.through=some d → d=s.asOf.day) ∧
  (∀ e ∈ i.base.story.raw.events, Separate s (atEvent e) ∧ material i s.asOf e=true) ∧
  (∀ d ∈ i.documents, Separate s (stampOf d)) ∧
  (∀ p ∈ i.payouts, Separate s (atEvent p.event)) ∧
  (∀ o ∈ i.base.offers, dated s.asOf (i.base.facts.maturity o.source o.path)=true) ∧
  (∀ r ∈ i.base.story.rules.reimbursements, dated s.asOf (i.base.facts.maturity r.source r.path)=true)

theorem simultaneous_iff (i s) : simultaneous i s=true ↔ OneCut i s := by
  cases h : i.base.story.through <;>
    simp [OneCut,simultaneous,h,Option.all,List.all_eq_true,placed_iff,and_assoc]

end Dogma.Repeat.Immediate
