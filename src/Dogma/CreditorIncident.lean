import Dogma.CreditorWindow
import Dogma.ReceiverRoster



set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Redress.Cooperate.Episode
open Receiver (Matter)
structure Occurrence where
  id : Key
  event : DefaultTime.Block
  span : Delay.Span
  unit : Nat
  deriving Repr,DecidableEq

def subject (x : Occurrence) : Matter :=
  ⟨x.id,x.span.debt,x.unit,x.event.fromTime⟩

def origin (f : DefaultTime.Case) (x : Occurrence) :=
  {f with cut:=x.event.fromTime}

def verified (f : DefaultTime.Case) (c : Delay.Calendar) (x : Occurrence) (t : Moment) :=
  f.claim==c.debt && x.event.fromTime.through f.cut && f.cut.through t &&
    decide (x.span∈c.barriers) && x.span.part.covers x.unit &&
    interval true (origin f x) x.event x.span.part x.span.finish==some x.span &&
    Delay.openAt c x.unit x.event.fromTime

def Facts (f : DefaultTime.Case) (c : Delay.Calendar) (x : Occurrence) (t : Moment) :=
  f.claim=c.debt ∧ x.event.fromTime.through f.cut=true ∧ f.cut.through t=true ∧
    x.span∈c.barriers ∧ x.span.part.lo≤x.unit ∧ x.unit<x.span.part.hi ∧
    current true (origin f x) x.event=true ∧ x.event∈f.blocked ∧
    stillOpen (origin f x) x.span.part=true ∧ x.event.fromTime.earlier x.span.finish=true ∧
    x.event.cured.all (x.span.finish.through ·)=true ∧
    Delay.Span.mk f.claim x.span.part x.event.fromTime x.span.finish f.noOtherWay false=x.span ∧
    Delay.openAt c x.unit x.event.fromTime=true

theorem verified_iff (f c x t) : verified f c x t=true ↔ Facts f c x t := by
  simp [verified,Facts,Delay.Part.covers,attached,origin,and_assoc]

theorem happened (f c x t) (h : Facts f c x t) :
    DefaultTime.Mora (origin f x) ∧ x.span.start=x.event.fromTime ∧
    c.debt=x.span.debt ∧ Delay.creditor c x.unit x.event.fromTime=true := by
  obtain ⟨g,_,_,m,lo,hi,r,j,s,i,_,e,a⟩ := h
  have k : x.span.start=x.event.fromTime := congrArg Delay.Span.start e.symm
  have d : c.debt=x.span.debt := g.symm.trans (congrArg Delay.Span.debt e)
  have h0 : ordinary true (origin f x)=true := List.any_eq_true.mpr ⟨_,j,r⟩
  have l : x.span.part.fits c.debt.units=true := by
    rw [←g]
    exact (Bool.and_eq_true ..).mp s |>.1
  refine ⟨ready _ _ h0,k,d,(Bool.and_eq_true ..).mpr ⟨a,List.any_eq_true.mpr ⟨_,m,?_⟩⟩⟩
  simp [Delay.affects,Delay.ongoing,k,i,Delay.Part.covers,lo,hi,d.symm,l,Moment.through_iff]

structure Account where
  issue : Matter
  defence : Defence
  loss : Loss
  deriving Repr,DecidableEq

def inspect (f : DefaultTime.Case) (c : Delay.Calendar) (x : Occurrence) (t : Moment) (a : Account) :=
  let s := x.event.fromTime
  if verified f c x t && a.issue==subject x && !a.defence.close.any (·.earlier s) then
    some (liable .all c.debt t (a.defence.atEvent s),recover .all c x.unit s t a.defence a.loss)
  else none

theorem absolved (f c x t a) : inspect f c x t a=some (.no,none) ↔
    Facts f c x t ∧ a.issue=subject x ∧ a.defence.close.any (·.earlier x.event.fromTime)=false ∧
    Window.Supported x.event.fromTime t c.debt a.defence := by
  simp only [inspect,←Window.byDeadline,←verified_iff]
  split
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
    simp only [Option.some.injEq,Prod.mk.injEq,h.1.1,h.1.2,h.2,true_and]
    refine ⟨And.left,fun g => ⟨g,?_⟩⟩
    simp [recover,g,consequence]
  next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
    exact iff_of_false (by simp) (fun q => h ⟨⟨q.1,q.2.1⟩,q.2.2.1⟩)

def review (f : DefaultTime.Case) (c : Delay.Calendar) (x : Occurrence) (t : Moment)
    (u : Receiver.File) (l : Loss) :=
  if verified f c x t && u.issue==subject x then Receiver.decision u c t l else none

theorem award (f c x t u l p e z) : review f c x t u l=some (p,e,some z) ↔
    Facts f c x t ∧ u.issue=subject x ∧ Receiver.Linked u c t ∧ p=c.debt.creditor ∧
    e=.yes ∧ Receiver.state u t=.yes ∧ Interest (reverse c.debt x.event.fromTime) t l ∧
    l.id≠c.debt.key ∧ newDuty (reverse c.debt x.event.fromTime) l=z := by
  simp only [review,←verified_iff]
  split
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have eq : u.issue.start=x.event.fromTime := by rw [h.2];rfl
    simp only [Receiver.loss,eq,h.1,h.2,true_and]
    rfl
  next h =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact iff_of_false (by simp) (fun q => h ⟨q.1,q.2.1⟩)
end Dogma.Redress.Cooperate.Episode
