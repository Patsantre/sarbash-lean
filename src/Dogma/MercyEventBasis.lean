import Dogma.FineLoss
import Dogma.LenityExamples
import Dogma.Mercy




set_option autoImplicit false
namespace Dogma.MercyEvent
open Forfeit Forfeit.Law.File Forfeit.Law.File.Fine Forfeit.Court
open Forfeit.Court.Bench

structure History where
  claim : Claim
  payments : List (Item Delivery)

def fee (h : History) := Compensate.charge h.claim h.claim.original
def cut (h : History) := h.claim.page.asOf
def paid (h : History) := volume (fee h) (cut h) h.payments

def certified (c : Claim) :=
  c.page.papers.active.earlier c.missed && decide (fileRows c.page ≠ []) &&
    (fileRows c.page).all fun r => (present c.page r).any fun q =>
      sameDemand c q && decideOne c.page q == some (.owed c.original)



def Baseline (c : Claim) : Prop :=
  c.page.papers.active.earlier c.missed=true ∧ fileRows c.page ≠ [] ∧
  ∀ r ∈ fileRows c.page, ∃ q, present c.page r=some q ∧ q ∈ options c.page ∧
    Redress.Fault.liable (Redress.Fault.resolve .business .text
      c.page.incident.file c.page.asOf)=.yes ∧
    c.principal=c.page.calendar.debt ∧ c.missed=c.page.calendar.due ∧
    c.penalty≠c.principal.key ∧ c.original=q.title.chosen.tariff.fine ∧
    c.origin=q.title.chosen.origin

theorem certified_iff (c) : certified c=true ↔ Baseline c := by
  simp only [certified,Baseline,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  cases present c.page r with
  | none => simp [Option.any]
  | some q =>
    simp only [Option.any,Bool.and_eq_true,beq_iff_eq,owed,Bench.identified,
      Option.some.injEq,subject]
    constructor
    · rintro ⟨w,m,a,_⟩
      exact ⟨q,rfl,m,a,w⟩
    · rintro ⟨_,rfl,m,a,w⟩
      exact ⟨w,m,a,w.2.2.2.1.symm⟩

theorem originalFacts (c) (a : Baseline c) :
    unanimous c.page=some (.owed c.original) ∧
    c.missed=c.page.incident.file.breach.event ∧
    c.missed=c.page.calendar.due ∧ c.missed.earlier c.page.asOf=true ∧
    0<c.original := by
  obtain ⟨_,ne,all⟩ := a
  have same : unanimous c.page=some (.owed c.original) := by
    apply (Forfeit.Law.File.Fine.exact ..).mpr
    refine ⟨ne,?_⟩
    intro r m
    obtain ⟨q,p,k,l,_,_,_,f,_⟩ := all r m
    exact ⟨q,p,k,l,f.symm⟩
  cases e : fileRows c.page with
  | nil => exact False.elim (ne e)
  | cons r _ =>
    obtain ⟨q,_,k,_,_,date,_,f,_⟩ := all r (by simp [e])
    obtain ⟨b,d,_⟩ := (offered ..).mp k
    obtain ⟨_,_,_,event,later,_⟩ := period _ b
    have pos : 0<c.original := by
      simp only [fixed,Bool.and_eq_true,decide_eq_true_eq] at d
      exact f.symm ▸ d.1.1
    exact ⟨same,date.trans event.symm,date,date.symm ▸ later,pos⟩

def valid (h : History) :=
  certified h.claim && Trace.ordered h.payments &&
    h.payments.all fun e => h.claim.missed.earlier e.time && e.time.through (cut h) &&
      (fee h).direct e

def Ready (h : History) :=
  Baseline h.claim ∧ Trace.Admissible h.payments ∧
    ∀ e ∈ h.payments, h.claim.missed.earlier e.time=true ∧
      e.time.through (cut h)=true ∧ Qualifies (fee h) e

theorem valid_iff (h) : valid h=true ↔ Ready h := by
  simp only [valid,Ready,Bool.and_eq_true,certified_iff,Trace.ordered_iff,
    List.all_eq_true,direct_iff,and_assoc]

def prior (h : History) (id : Key) (t : Moment) :=
  h.payments.all fun e => e.uid != id && e.time.earlier t

theorem prior_iff (h i t) : prior h i t=true ↔
    ∀ e ∈ h.payments, e.uid≠i ∧ e.time.earlier t=true := by
  simp [prior,List.all_eq_true]

inductive Way where
  | advance (signed : Moment)
  | total (signed : Moment)
  | rest (signed : Moment)
  | pact (signed : Moment)
  | silent (received : Moment)
  | refused (when : Moment)
  | opposed
  | pending (received : Moment)
  | undelivered
  | harmed
  deriving DecidableEq, Repr

structure Report where
  way : Way
  arose : Nat
  received : Nat
  adjusted : Nat
  forgiven : Nat
  due : Nat
  deriving DecidableEq, Repr



def close (h : History) (w : Way) (face change waived : Nat) :=
  let used := paid h + change + waived
  if used < face then some (Report.mk w face (paid h) change waived (face-used)) else none

def Balance (h : History) (w : Way) (face change waived : Nat) (z : Report) :=
  z.way=w ∧ z.arose=face ∧ Received (fee h) (cut h) h.payments z.received ∧
    z.adjusted=change ∧ z.forgiven=waived ∧
    z.received+z.adjusted+z.forgiven+z.due=z.arose ∧ 0<z.due

theorem close_iff (h w n a f z) : close h w n a f=some z ↔ Balance h w n a f z := by
  cases z
  simp only [close,Defects.if_result,Option.some.injEq,Report.mk.injEq,Balance,←received_iff,paid]
  constructor
  · rintro ⟨lt,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,by omega,by omega⟩
  · rintro ⟨rfl,rfl,k,rfl,rfl,b,d⟩
    exact ⟨by omega,rfl,rfl,k,rfl,rfl,by omega⟩

end Dogma.MercyEvent
