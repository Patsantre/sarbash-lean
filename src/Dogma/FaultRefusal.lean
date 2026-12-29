import Dogma.LawfulMeasure
import Dogma.FaultBurden


set_option autoImplicit false
namespace Dogma.Redress.Fault.Refusal
open ExchangeFile.Recovery (Reverse Direct classify covered shielded asOf)
open Exchange (Choice Case effective)

theorem noClaim (u w a t) (h : Regular a t)
    (k : visible a.wrongful (record a.close t)=.no) :
    resolve u w a t=.lawful ∧
    (∀ l,award u w a t l=none) ∧ observedBearer u a t=none := by
  have p := (lawful u w a t h).mpr (.inr k)
  have q : a.wrongful.fact=.no := by
    unfold visible at k
    split at k <;> first | contradiction | assumption
  refine ⟨p,fun l => ?_,?_⟩
  · simp [award,p,liable]
  · simp [observedBearer,bearer,q]

structure Objection where
  how : Facts
  ascribed : Option Degree
  proof : Review
  omission : Incident
  reason : Reverse

def refusal (a : Case) (v : Choice) :=
  Incident.mk a.p.second v.declaration.time .missing

def dossier (q : Objection) (t : Moment) : File :=
  ⟨q.how,q.omission,⟨t,.no⟩,q.ascribed.map (fun g => (t,g)),q.proof,[],some t⟩

def examine (a : Case) (v : Choice) (t : Moment) (q : Objection) :=
  if (classify a v t false q.reason).isSome && q.omission==refusal a v &&
      q.omission.event.through t then some (dossier q t) else none

theorem reason (a v t q f) : examine a v t q=some f ↔
    effective (asOf a t) v t false=true ∧ Direct a v t q.reason ∧
    q.omission=refusal a v ∧ q.omission.event.through t=true ∧ dossier q t=f := by
  have v1 : (classify a v t false q.reason).isSome=true ↔
      effective (asOf a t) v t false=true ∧ Direct a v t q.reason := by
    simp only [Option.isSome_iff_exists,covered]
    simp
  unfold examine
  split <;> rename_i h <;> simp only [Bool.and_eq_true,beq_iff_eq,v1] at h
  · rw [Option.some.injEq]
    exact ⟨fun j => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2,j⟩,fun j => j.2.2.2.2⟩
  · simp [←and_assoc, h]

theorem legal (a v t q f) (k : examine a v t q=some f) (u w) :
    f.breach=⟨a.p.second,v.declaration.time,.missing⟩ ∧
    resolve u w f t=.lawful ∧ award u w f t q.reason.loss=none ∧
    observedBearer u f t=none := by
  obtain ⟨ok,_,d,stamp,rfl⟩ := (reason ..).mp k
  have dist : q.omission.debt.debtor≠q.omission.debt.creditor := by
    have distinct := ((Exchange.available_iff ..).mp
      ((Bool.and_eq_true ..).mp ok).2).1
    rw [d];change a.p.second.debtor≠a.p.second.creditor
    simp [Exchange.Linked,asOf] at distinct
    obtain ⟨_,_,dif,p,q,_⟩ := distinct
    rw [←p,←q]; exact Ne.symm dif
  have before : t.earlier q.omission.event=false := by
    rw [←Bool.not_eq_true,Moment.before_iff];rw [Moment.through_iff] at stamp;omega
  have self : t.through t=true := (Moment.through_iff ..).mpr (.inr ⟨rfl,Nat.le_refl _⟩)
  have rg : Regular (dossier q t) t := by
    cases h : q.ascribed <;> simp [Regular,dossier,invalidRecord,obstacleRows,aliases,
      attributed,h,Option.any,stamp,before,dist]
  have wrong : visible (dossier q t).wrongful (record (dossier q t).close t)=.no := by
    simp [dossier,visible,record,self]
  obtain ⟨x,y,j⟩ := noClaim u w _ _ rg wrong
  exact ⟨d,x,y _,j⟩

end Dogma.Redress.Fault.Refusal
