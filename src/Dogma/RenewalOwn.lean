import Dogma.RenewalPackage
import Dogma.RenewalDeadline




set_option autoImplicit false
namespace Dogma.Renewal.Supplement.Version.Accessory
open Security Security.Statement

def own (x : Version.File) (f : Annex) :=
  f.main.first.b.debtor == x.instrument.relation.provider

def valid (x : Version.File) (f : Annex) :=
  let r := x.instrument.relation
  matched x.history f.main && x.prior==f.record.first &&
    r.main==f.main.first.b && Backing.attaches r && r.method != .independentGuarantee

def Ready (x : Version.File) (f : Annex) (t : Moment) :=
  matched x.history f.main=true ∧ x.prior=f.record.first ∧
    x.instrument.relation.main=f.main.first.b ∧ Backing.Tied x.instrument.relation ∧
    x.instrument.relation.method≠.independentGuarantee ∧ f.main.effective.through t=true

def Assented (x : Version.File) (f : Annex) :=
  x.agreed=true ∧ (f.main.first.b.debtor=x.instrument.relation.provider ∨
    ∃ p ∈ x.consents, p.2=f.record ∧
      (p.1.anyRemainder=true → p.1.original=x.history.original) ∧ Assents f.main x.instrument p.1)

def keep (x : Version.File) (f : Annex) :=
  x.agreed && (own x f || x.consents.any (signed x f))

def assess (v : Reading) (f : Annex) (t : Moment) (x : Version.File) :=
  if valid x f && f.main.effective.through t then
    let a := result v f t .noOther
    some (commands f a,if a != Effect.substituted then Outcome.unchanged
      else if keep x f then .linked else .released)
  else none

theorem ready_iff (x f t) :
    (valid x f && f.main.effective.through t)=true ↔ Ready x f t := by
  simp [Ready,valid,Backing.attaches_iff,and_assoc]

theorem keep_iff (x f) : keep x f=true ↔ Assented x f := by
  simp [keep,own,Assented,List.any_eq_true,signed_iff]

theorem answer (v f t x l y) :
    assess v f t x=some (l,y) ↔ Ready x f t ∧
      ((applyTo v f t=false ∧ l=[original f] ∧ y=.unchanged) ∨
       (applyTo v f t=true ∧ l=[replacement f] ∧
         ((Assented x f ∧ y=.linked) ∨ (¬Assented x f ∧ y=.released)))) := by
  rw [←ready_iff,←keep_iff]
  cases a : valid x f && f.main.effective.through t <;>
    cases b : applyTo v f t <;> cases k : keep x f <;>
    simp [assess,result,commands,a,b,k,eq_comm (a:=l),eq_comm (a:=y)]

theorem own_iff (v f t x) (same : f.main.first.b.debtor=x.instrument.relation.provider) :
    (assess v f t x=some ([replacement f],.linked) ↔
       Ready x f t ∧ applyTo v f t=true ∧ x.agreed=true) ∧
    (assess v f t x=some ([replacement f],.released) ↔
       Ready x f t ∧ applyTo v f t=true ∧ x.agreed=false) := by
  simp [answer,Assented,same]

theorem third (v f t x) (other : f.main.first.b.debtor≠x.instrument.relation.provider) :
    assess v f t x=report v f t x := by
  simp [assess,report,valid,Version.valid,keep,own,other]

theorem replaced {v f t x l} (h : assess v f t x=some (l,.linked) ∨
    assess v f t x=some (l,.released)) :
    SameAct f t ∧ original f ∉ l ∧ l=[replacement f] ∧
      f.main.first.b.units+amount x.history f.main=x.history.original.b.units := by
  have a : Ready x f t ∧ applyTo v f t=true ∧ l=[replacement f] := by
    rcases h with h|h <;> rw [answer] at h <;>
      exact ⟨h.1, (h.2.resolve_left (by simp)).1,(h.2.resolve_left (by simp)).2.1⟩
  have r := Version.exact v f t .noOther ((selected ..).1.mpr a.2.1)
  have e := r.2.2.2
  rw [r.2.2.1,←a.2.2] at e
  exact ⟨r.1,e,a.2.2,(remainder _ _ a.1.1).2.1⟩
end Dogma.Renewal.Supplement.Version.Accessory
