import Dogma.PerformanceCompletion
import Dogma.DelayClaim
import Dogma.ReleaseAcceptance





set_option autoImplicit false
namespace Dogma.Accepted.After
open Redress Redress.Delay

def period (f : File) : Part := ⟨0,f.order.claim.units⟩
def calendar (f : File) : Calendar :=
  ⟨f.order.claim,f.order.due,[(period f,f.goods.act.time)],[]⟩

def acceptedLate (f : File) (t : Moment) :=
  entered f t && f.order.claim.debtor != f.order.claim.creditor &&
  f.goods.act.uid != f.order.claim.source && f.decision.uid != f.order.claim.source &&
  Standard.response .alternative f.order.atPlace f.goods.place==.yes &&
  !f.faulty && !f.otherGround && late f && f.awards.isEmpty &&
  f.decision.what.finalReceipt==.yes

def DeliveryAt (f : File) (t : Moment) :=
  Frame f t ∧ f.order.claim.debtor≠f.order.claim.creditor ∧
  f.goods.act.uid≠f.order.claim.source ∧ f.decision.uid≠f.order.claim.source ∧
  Standard.Allowed .alternative f.order.atPlace f.goods.place ∧
  f.faulty=false ∧ f.otherGround=false ∧ f.order.due.earlier f.goods.act.time=true ∧
  f.awards=[] ∧ f.decision.what.finalReceipt=.yes

theorem accepted_iff (f t) : acceptedLate f t=true ↔ DeliveryAt f t := by
  have empty (xs : List (Item Sum)) : xs.isEmpty=true ↔ xs=[] := by
    cases xs <;> simp [List.isEmpty]
  simp only [acceptedLate,DeliveryAt,late,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,
    entered_iff,beq_iff_eq,Standard.correct_iff,empty,and_assoc]




def subsequent (a : Fault.File) :=
  (a.wrongful.fact==.unknown || a.breach.event.earlier a.wrongful.atTime) &&
    a.grade.all (fun p => a.breach.event.earlier p.1) &&
    a.close.all a.breach.event.earlier

def Later (a : Fault.File) :=
  (a.wrongful.fact=.unknown ∨ a.breach.event.earlier a.wrongful.atTime=true) ∧
  (∀ u g, a.grade=some (u,g) → a.breach.event.earlier u=true) ∧
  (∀ u, a.close=some u → a.breach.event.earlier u=true)

theorem subsequent_iff (a) : subsequent a=true ↔ Later a := by
  unfold subsequent Later
  cases a.grade with
  | none => cases a.close <;> simp [Option.all,and_assoc]
  | some x => cases x; cases a.close <;> simp [Option.all,and_assoc]

def review (f : File) (t : Moment) (a : Fault.File) (x : Edge.Record) :=
  if acceptedLate f t && a.breach.debt==f.order.claim && a.breach.event==f.order.due &&
      a.breach.kind==Breach.missing then
    if subsequent a then
      some (classify .acceptance f true,Fault.resolve .business .text a t,
        Edge.calculate (calendar f) (period f) a t x)
    else some (classify .acceptance f true,.inconsistent,none)
  else none

theorem ended {f t} (h : DeliveryAt f t) :
    classify .acceptance f true=.ended ∧
    classify .qualitySurvives f true=.ended ∧
    Completion.read .delivery f t=[.noConclusion] := by
  obtain ⟨_,_,_,_,_,ok,absent,missed,_⟩ := h
  refine ⟨(Release.consistent _ absent ok).1,(Release.consistent _ absent ok).2,?_⟩
  have p : ¬ Proper f := by
    intro a
    rw [Moment.before_iff] at missed
    have k := a.1.2.2.1
    omega
  have b : State.ended ∉ Completion.read .delivery f t :=
    fun z => p ((Completion.direct ..).mp z).2.2
  simp only [Completion.read,Completion.title] at b ⊢
  split <;> simp_all

theorem award (f t a x v b) : review f t a x=some (.ended,v,some b) ↔
    DeliveryAt f t ∧ Later a ∧ Edge.Established (calendar f) (period f) a t x ∧
    Fault.resolve .business .text a t=v ∧ Fault.liable v=.yes ∧
    Redress.Interest a.breach t x.damage ∧ x.damage.id≠f.order.claim.key ∧
    newDuty a.breach x.damage=b := by
  unfold review
  constructor
  · intro h; split at h
    · next g =>
      simp only [Bool.and_eq_true,accepted_iff,beq_iff_eq,and_assoc] at g
      obtain ⟨k,i,_,_⟩ := g
      split at h
      · next z =>
        simp only [Option.some.injEq,Prod.mk.injEq,Edge.claim] at h
        exact ⟨k,(subsequent_iff a).mp z,h.2.2.1,h.2.1,h.2.1 ▸ h.2.2.2.1,h.2.2.2.2.1,by
          rw [← i]; exact h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
      · simp at h
    · cases h
  · rintro ⟨k,phase,h,rfl,w,j,m,n⟩
    have debt : a.breach.debt=f.order.claim := h.1 ▸ h.2.1
    have dt : a.breach.event=f.order.due := h.1 ▸ h.2.2.1
    have mode : a.breach.kind=.missing := h.1 ▸ h.2.2.2.1
    have e := (Edge.claim ..).mpr ⟨h,w,j,by rw [debt]; exact m,n⟩
    simp [(accepted_iff ..).mpr k,debt,dt,mode,(ended k).1,e,(subsequent_iff ..).mpr phase]

theorem noRevival {f t a x s v o} (h : review f t a x=some (s,v,o)) :
    s=.ended ∧ DeliveryAt f t ∧ a.breach.debt=f.order.claim := by
  unfold review at h
  split at h
  · next g =>
    simp only [Bool.and_eq_true,accepted_iff,beq_iff_eq,and_assoc] at g
    split at h <;> cases h <;> exact ⟨(ended g.1).1,g.1,g.2.1⟩
  cases h

theorem separate {f t a x s v b} (h : review f t a x=some (s,v,some b)) :
    s=.ended ∧ b.key≠f.order.claim.key ∧ b.source=f.order.claim.key ∧
    b.debtor=f.order.claim.debtor ∧ b.creditor=f.order.claim.creditor ∧
    b.object=.money x.damage.currency ∧ b.units=x.damage.units ∧ 0<b.units := by
  obtain ⟨rfl,_,e⟩ := noRevival h
  obtain ⟨_,_,_,_,_,i,k,rfl⟩ := (award ..).mp h
  have debtor := congrArg Bond.debtor e
  have creditor := congrArg Bond.creditor e
  exact ⟨rfl,k,congrArg Bond.key e,debtor,creditor,
    rfl,rfl,i.2.2.2.2.2.2.2⟩

theorem afterLimit {f t a x s v b} (h : review f t a x=some (s,v,some b)) :
    (a.wrongful.fact≠.unknown → f.order.due.earlier a.wrongful.atTime=true) ∧
    (∀ u g, a.grade=some (u,g) → f.order.due.earlier u=true) ∧
    (∀ u, a.close=some u → f.order.due.earlier u=true) := by
  obtain ⟨rfl,_,_⟩ := noRevival h
  obtain ⟨_,p,g,_⟩ := (award ..).mp h
  have tm : a.breach.event=f.order.due := g.1 ▸ g.2.2.1
  rw [← tm]
  exact ⟨fun k => p.1.resolve_left k,p.2⟩

end Dogma.Accepted.After
