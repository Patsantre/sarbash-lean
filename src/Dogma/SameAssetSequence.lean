import Dogma.SameAssetReceipt



set_option autoImplicit false
namespace Dogma.Reserve.SameAsset.Sequence
open Refunds (Case)

structure History where
  initial : Case
  received : Item Steps.Credit
  terms : Steps.Policy
  transfers : Steps.History
  untilChange : Moment
  finalReturns : Refunds.History
  seen : Moment

def linked (x : Case) (e : Item Steps.Credit) :=
  let w := x.file.funding
  e.what.received && e.deal==w.deal && e.time==w.time &&
    e.what.sender==w.payer && e.what.recipient==w.payee &&
    e.what.asset==w.asset && e.what.units==w.sent

def Original (x : Case) (e : Item Steps.Credit) :=
  e.what.received=true ∧ e.deal=x.file.funding.deal ∧ e.time=x.file.funding.time ∧
  e.what.sender=x.file.funding.payer ∧ e.what.recipient=x.file.funding.payee ∧
  e.what.asset=x.file.funding.asset ∧ e.what.units=x.file.funding.sent

theorem initial_iff (x e) : linked x e=true ↔ Original x e := by
  simp only [linked,Original,Bool.and_eq_true,beq_iff_eq,and_assoc]

def event (e : Steps.Entry) := match e.what with
  | .event i => i
  | .money i _ => i

def free : Redirect → Bool
  | .none => true
  | _ => false

def ids (h : History) :=
  h.received.uid :: (h.transfers.map Item.uid ++
    (Refunds.atTime h.finalReturns h.seen).map Item.uid)

def window (h : History) :=
  linked h.initial h.received && h.initial.discharge.isNone && free h.initial.redirect &&
  h.untilChange.through h.seen && h.untilChange.earlier h.initial.file.trigger.atTime &&
  EventKeys.distinct (ids h) &&
  h.transfers.all (fun a => a.time.through h.untilChange && event a != h.initial.file.pact.event) &&
  (Refunds.atTime h.finalReturns h.seen).all (fun a => h.untilChange.earlier a.time)

def Window (h : History) :=
  Original h.initial h.received ∧ h.initial.discharge=none ∧ h.initial.redirect=.none ∧
  h.untilChange.through h.seen=true ∧ h.untilChange.earlier h.initial.file.trigger.atTime=true ∧
  EventKeys.Unique (ids h) ∧
  (∀ a ∈ h.transfers, a.time.through h.untilChange=true ∧ event a ≠ h.initial.file.pact.event) ∧
  (∀ a ∈ Refunds.atTime h.finalReturns h.seen, h.untilChange.earlier a.time=true)

theorem window_iff (h) : window h=true ↔ Window h := by
  have e (u : Redirect) : free u=true ↔ u=.none := by cases u <;> simp [free]
  simp only [window,Window,Bool.and_eq_true,initial_iff,Option.isNone_iff_eq_none,e,
    EventKeys.distinct_iff,List.all_eq_true,bne_iff_ne,and_assoc]


def remaining (x : Case) (b : Steps.Book) : Case :=
  {x with file:={x.file with funding:={x.file.funding with sent:=b.cash}}}

def close (h : History) (n : Need) : Option (Steps.Book × Result) := do
  let b ← InKind.changes h.initial.file h.terms h.transfers h.untilChange
  if window h && decide (b.payable=0 ∧ b.expected=0) then
    (assess (remaining h.initial b) h.finalReturns h.seen n).map (fun z => (b,z))
  else none

def SequenceOf (h : History) (n : Need) (b : Steps.Book) (z : Result) :=
  Window h ∧ InKind.Itemized h.initial.file h.untilChange ∧
  occurs h.initial.file.pact h.initial.file.funding h.initial.file.trigger h.untilChange=false ∧
  Steps.Plan h.initial.file.pact h.initial.file.funding h.terms h.transfers h.untilChange b ∧
  b.payable=0 ∧ b.expected=0 ∧
  Answer (remaining h.initial b) h.finalReturns h.seen n z

theorem close_iff (h n b z) : close h n=some (b,z) ↔ SequenceOf h n b z := by
  simp only [close,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨q,k,r⟩
    obtain ⟨i,u,p⟩ := (InKind.sameSteps ..).mp k
    split at r
    · next a =>
      obtain ⟨w,g⟩ := (Bool.and_eq_true ..).mp a
      obtain ⟨y,f,o⟩ := Option.map_eq_some.mp r
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj o
      obtain ⟨d,e⟩ := of_decide_eq_true g
      exact ⟨(window_iff ..).mp w,i,u,p,d,e,(answer_iff ..).mp f⟩
    · cases r
  rintro ⟨w,i,u,p,d,e,r⟩
  exact ⟨b,(InKind.sameSteps ..).mpr ⟨i,u,p⟩,by
    simp [(window_iff ..).mpr w,d,e,(answer_iff ..).mpr r]⟩

end Dogma.Reserve.SameAsset.Sequence
