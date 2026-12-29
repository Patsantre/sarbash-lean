import Dogma.OwnDeliveryBridge




set_option autoImplicit false
namespace Dogma.Cession.OwnDelivery.Tender
open Mail Redress

def beforeOffer (f : File) (e : Quality.Event) :=
  review f.initial f.box e.act.time f.trail

def apart (f : File) (t : Moment) (e : Quality.Event) :=
  f.trail.all fun x => !x.time.through t || (x.uid != e.act.uid && x.time != e.act.time)

def Separate (f : File) (t : Moment) (e : Quality.Event) :=
  ∀ x ∈ f.trail, x.time.through t=true → x.uid ≠ e.act.uid ∧ x.time ≠ e.act.time

theorem apart_iff (f t e) : apart f t e=true ↔ Separate f t e := by
  simp only [apart,Separate,List.all_eq_true]
  apply forall_congr'; intro x
  apply forall_congr'; intro _
  cases x.time.through t <;> simp

def stands (f : File) (t : Moment) (e : Quality.Event) :=
  e.act.time.through f.act.whenDue && f.act.whenDue.through t && apart f t e &&
    (beforeOffer f e).any (fun a => (snapshot f).any fun b =>
      a.current == b.current && a.history == b.history)

def Same (f : File) (t : Moment) (e : Quality.Event) :=
  e.act.time.through f.act.whenDue=true ∧ f.act.whenDue.through t=true ∧ Separate f t e ∧
  ∃ a b, review f.initial f.box e.act.time f.trail=some a ∧
    review f.initial f.box f.act.whenDue f.trail=some b ∧
    a.current=b.current ∧ a.history=b.history

theorem stands_iff (f t e) : stands f t e=true ↔ Same f t e := by
  cases k : review f.initial f.box e.act.time f.trail <;>
    cases g : review f.initial f.box f.act.whenDue f.trail <;>
      simp [stands,Same,beforeOffer,snapshot,k,g,apart_iff,Option.any,and_assoc]

def ready (f : File) (t : Moment) :=
  match f.event.response with
  | .refusal e _ => stands f t e
  | _ => true

def Matched (f : File) (t : Moment) :=
  ∀ e yes, f.event.response=.refusal e yes → Same f t e

theorem ready_iff (f t) : ready f t=true ↔ Matched f t := by
  cases g : f.event.response <;> simp [ready,Matched,g,stands_iff]



structure Result where
  balance : Option Bond
  reviewOfConduct : Option Answer
  deriving Repr, DecidableEq

def decideCase (f : File) (t : Moment) (d : Record) (v : Option Estimate) : Result :=
  ⟨if f.act.whenDue.through t then principal f else none,
   if ready f t then some (evaluate f t d v) else none⟩

theorem decision (f t d v a) :
    (decideCase f t d v).reviewOfConduct=some a ↔ Matched f t ∧ Allowed f t d v a := by
  simp [decideCase,Defects.if_result,ready_iff,evaluate_iff]

theorem amount (f t d v b) : (decideCase f t d v).balance=some b ↔
    f.act.whenDue.through t=true ∧
    let es := f.trail.filter (fun x => x.time.through f.act.whenDue)
    Trace.Admissible es ∧ ∃ s, History f.box (beginAt f.initial) es s ∧ s.current.b=b := by
  simp only [decideCase,Defects.if_result,principal_iff]

def filing (f : File) (t : Moment) (raw : Cooperate.Receiver.File) (v : Option Estimate) :=
  (fromEvidence f t raw).bind fun d => (decideCase f t d v).reviewOfConduct

theorem filing_iff (f t raw v a) : filing f t raw v=some a ↔
    ∃ s, Facts f t s ∧ raw.issue=matter f s ∧
      Cooperate.Receiver.Linked raw (Defence.Failure.calendar s f.act) t ∧
      Matched f t ∧ Allowed f t ⟨raw.issue,Cooperate.Receiver.reply raw t⟩ v a := by
  simp only [filing,Option.bind_eq_some,fromEvidence_iff,decision]
  constructor
  · rintro ⟨_,⟨s,h,i,g,rfl⟩,w⟩
    exact ⟨s,h,i,g,w⟩
  · rintro ⟨s,h,i,g,w⟩
    exact ⟨_,⟨s,h,i,g,rfl⟩,w⟩

end Dogma.Cession.OwnDelivery.Tender
