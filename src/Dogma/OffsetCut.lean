import Dogma.OffsetRoles
import Dogma.CessionNoticeForms
import Dogma.CessionWarranty
set_option autoImplicit false
namespace Dogma.Offset.Cut



inductive View where
  | realBefore | list321 | words322 | codeStrict | codeInclusive
  deriving Repr, DecidableEq
structure Proof where
  basis : Moment
  arisen : Moment
  term : Term
  currentEarly : Bool := false
  freeBefore : Bool := true
  deriving Repr, DecidableEq

def before (t : Term) (u : Moment) :=
  match t with
  | .on d => d.earlier u
  | _ => true

def Prior (t : Term) (u : Moment) :=
  t=.missing ∨ t=.demand ∨ ∃ d, t=.on d ∧ d.earlier u=true
theorem before_iff (t : Term) (u : Moment) : before t u=true ↔ Prior t u := by
  cases t <;> simp [before,Prior]

def origin (v : View) (a : Proof) (u : Moment) :=
  match v with
  | .realBefore => a.basis.earlier u && a.arisen.earlier u && a.freeBefore
  | .list321 => a.basis.earlier u
  | .words322 => a.basis.through u
  | .codeStrict => a.basis.earlier u && a.arisen.through u
  | .codeInclusive => a.basis.through u && a.arisen.through u

def Origin (v : View) (a : Proof) (u : Moment) :=
  match v with
  | .realBefore => a.basis.earlier u=true ∧ a.arisen.earlier u=true ∧ a.freeBefore=true
  | .list321 => a.basis.earlier u=true
  | .words322 => a.basis.through u=true
  | .codeStrict => a.basis.earlier u=true ∧ a.arisen.through u=true
  | .codeInclusive => a.basis.through u=true ∧ a.arisen.through u=true

theorem origin_iff (v : View) (a : Proof) (u : Moment) :
    origin v a u=true ↔ Origin v a u := by
  cases v <;> simp [origin,Origin,Bool.and_eq_true,and_assoc]

def atNotice (v : View) (extended : Bool) (a : Proof) (u : Moment) :=
  (before a.term u || (extended && a.currentEarly && a.freeBefore)) && origin v a u

theorem atNotice_iff (v : View) (e : Bool) (a : Proof) (u : Moment) :
    atNotice v e a u=true ↔
    (Prior a.term u ∨ e=true ∧ a.currentEarly=true ∧ a.freeBefore=true) ∧ Origin v a u := by
  simp [atNotice,Bool.and_eq_true,Bool.or_eq_true,before_iff,origin_iff,and_assoc]

theorem ranked (a : Proof) (u : Moment) (e : Bool) :
    (atNotice .realBefore e a u=true → atNotice .codeStrict e a u=true) ∧
    (atNotice .codeStrict e a u=true → atNotice .list321 e a u=true) ∧
    (atNotice .codeStrict e a u=true → atNotice .codeInclusive e a u=true) ∧
    (atNotice .list321 e a u=true → atNotice .words322 e a u=true) ∧
    (atNotice .codeInclusive e a u=true → atNotice .words322 e a u=true) := by
  simp only [atNotice_iff,Origin]
  have sub (p : Moment) (h : p.earlier u=true) : p.through u=true := by simp [Moment.through,h]
  exact ⟨fun ⟨x,y,z,_⟩ => ⟨x,y,sub _ z⟩,fun ⟨x,y,_⟩ => ⟨x,y⟩,
    fun ⟨x,y,z⟩ => ⟨x,sub _ y,z⟩,fun ⟨x,y⟩ => ⟨x,sub _ y⟩,fun ⟨x,y,_⟩ => ⟨x,y⟩⟩

def ordered (a : Proof) :=
  a.basis.through a.arisen && match a.term with
    | .on k => a.arisen.through k
    | _ => true
theorem ordered_iff (a : Proof) :
    ordered a=true ↔ a.basis.through a.arisen=true ∧
      ∀ k, a.term=.on k → a.arisen.through k=true := by
  cases h : a.term <;> simp [ordered,h,Bool.and_eq_true]

inductive Missing where | notYet | await
  deriving DecidableEq, Repr
inductive State where | received (u : Moment) | absent | unknown | conflict
  deriving DecidableEq, Repr
structure Reading where
  view : View := .realBefore
  early : Bool := false
  missing : Missing := .await
  deriving DecidableEq, Repr

def current (a : Proof) (t : Moment) :=
  a.arisen.through t && (due t a.term || a.currentEarly)
def screen (v : Reading) (a : Proof) (s : State) (t : Moment) :=
  if !ordered a then Evidence.conflict
  else match s with
  | .conflict => .conflict
  | .unknown => .unknown
  | .absent => if v.missing=.await then .unknown else Evidence.ofOption (some (current a t))
  | .received u =>
    if !u.through t then .conflict
    else Evidence.ofOption (some (current a t && atNotice v.view v.early a u))

theorem pass (v : Reading) (a : Proof) (s : State) (t : Moment) :
    screen v a s t=.yes ↔
    ordered a=true ∧ current a t=true ∧
    ((s=.absent ∧ v.missing=.notYet) ∨
     ∃ u, s=.received u ∧ u.through t=true ∧
       (Prior a.term u ∨ v.early=true ∧ a.currentEarly=true ∧ a.freeBefore=true) ∧ Origin v.view a u) := by
  simp only [← atNotice_iff]
  cases o : ordered a <;> cases s <;> simp [screen,o]
  · rename_i u
    cases f : u.through t <;> cases c : current a t <;> cases g : atNotice v.view v.early a u <;>
      simp [c,g,f,Evidence.ofOption]
  · cases k : v.missing <;> cases c : current a t <;> simp [k,c,Evidence.ofOption]

end Dogma.Offset.Cut
