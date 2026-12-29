import Dogma.RenewalOwn
set_option autoImplicit false
namespace Dogma.Renewal.Supplement.Version.Accessory
open Security

def data (x : Version.File) (f : Annex) : Backing.Carry.File :=
  ⟨x.instrument.relation,f.main.second.b,x.instrument.relation.provider,
    f.main.second.b.key,⟨x.agreed,false,own x f || x.consents.any (signed x f),false⟩,
    true,f.main.effective,x.instrument.limit⟩



structure Paper where
  written : Annex
  number : Key
  carry : Backing.Carry.File
  deriving DecidableEq

def document (v : Reading) (f : Annex) (t : Moment) (x : Version.File) :=
  if valid x f && applyTo v f t then some (Paper.mk f x.instrument.id (data x f))
  else none

def state (v f t x) :=
  (document v f t x).map (fun a => Backing.Carry.status a.carry true)

theorem issued (v f t x a) : document v f t x=some a ↔
    Ready x f t ∧ applyTo v f t=true ∧ a=⟨f,x.instrument.id,data x f⟩ := by
  rw [←ready_iff]
  cases u : applyTo v f t
  · simp [document,u]
  have d : f.main.effective.through t=true := by
    have b := (common_iff ..).mp ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp u).1).2
    exact b.2.2.2.2.2.2.1
  cases q : valid x f <;> simp [document,u,d,q,eq_comm (a:=a)]

theorem consistent (v f t x) :
    (state v f t x=some .carried ↔ assess v f t x=some ([replacement f],.linked)) ∧
    (state v f t x=some .released ↔ assess v f t x=some ([replacement f],.released)) := by
  have eq : Backing.Carry.continueWith (data x f)=keep x f := by
    simp [Backing.Carry.continueWith,data,keep]
  rw [answer,answer,←keep_iff]
  cases d : document v f t x with
  | none =>
    have no : ¬ (Ready x f t ∧ applyTo v f t=true) := by
      intro a
      have b := (issued v f t x _).mpr ⟨a.1,a.2,rfl⟩
      rw [d] at b
      contradiction
    by_cases b : Ready x f t
    · have e := mt (fun h => And.intro b h) no
      simp [state,d,b,e]
    simp [state,d,b]
  | some a =>
    obtain ⟨ok,u,rfl⟩ := (issued ..).mp d
    have no : (data x f).main.method≠.independentGuarantee := ok.2.2.2.2.1
    cases h : keep x f <;>
      simp [state,d,Backing.Carry.status,no,eq,ok,u,h]

def missed (v : Reading) (f : Annex) (t : Moment) (x : Version.File) :=
  state v f t x==some .carried && x.instrument.relation.method == .penalty &&
    f.main.effective.through f.main.second.due && f.main.second.due.earlier t



theorem delay (v f t x) : missed v f t x=true ↔
    Ready x f t ∧ applyTo v f t=true ∧ Assented x f ∧
    x.instrument.relation.method=.penalty ∧ f.main.effective.through f.main.second.due=true ∧
      f.main.second.due.earlier t=true := by
  simp [missed,(consistent ..).1,answer,and_assoc]
end Dogma.Renewal.Supplement.Version.Accessory
