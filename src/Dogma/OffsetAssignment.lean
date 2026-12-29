import Dogma.OffsetAnyLetter
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Offset.Triangle.ByAssignment
open Cession

theorem anyLetter (v f t) :
    entitlement v f t=some .yes ↔ ∃ n cut s z, post v f n t cut=some (s,z) := by
  rw [witness,possible_iff]
  constructor
  · rintro ⟨s,z,h⟩
    exact ⟨_,_,s,z,(post_iff ..).mpr h⟩
  rintro ⟨n,cut,s,z,h⟩
  obtain ⟨_,_,_,_,m,pos,_,_,b,_⟩ := (post_iff ..).mp h
  change z.counter+m=f.counter.b.units at b
  obtain ⟨y,k⟩ := reshape _ _ _ _ _ _ _ h 0 f.counter.b.units (by omega)
  exact ⟨s,y,(post_iff ..).mp k⟩

inductive Scope where | contract | analogous
  deriving Repr, DecidableEq
inductive Gap where | otherBasis | unconfirmedTransfer
  deriving Repr, DecidableEq

def applies (u : Scope) (f : File) :=
  match f.price.event.cause with
  | .agreement _ => true
  | _ => u == Scope.analogous

theorem applies_iff (u f) : applies u f=true ↔
    (∃ a, f.price.event.cause=.agreement a) ∨ u=.analogous := by
  cases h : f.price.event.cause <;> simp [applies,h]



def consult (u : Scope) (v : Cut.Reading) (f : File) (t : Moment) : Except Gap Evidence :=
  if applies u f then match entitlement v f t with
    | some e => .ok e
    | none => .error .unconfirmedTransfer
  else .error .otherBasis

def file (u : Scope) (v : Cut.Reading) (f : File) (n : Item Statement) (t cut : Moment) :
    Except Gap (Option (Share × Bal)) :=
  if applies u f then
    if (acquire f.price t).isSome then .ok (post v f n t cut)
    else .error .unconfirmedTransfer
  else .error .otherBasis

theorem filed (u v f n t cut s z) :
    file u v f n t cut=.ok (some (s,z)) ↔
    ((∃ a, f.price.event.cause=.agreement a) ∨ u=.analogous) ∧ Net v f n t cut s z := by
  rw [←applies_iff,←post_iff]
  unfold file
  cases applies u f <;> cases k : acquire f.price t <;> simp [post,k]

theorem usable (u v f t) :
    consult u v f t=.ok .yes ↔ ∃ n cut s z, file u v f n t cut=.ok (some (s,z)) := by
  have eq : consult u v f t=.ok .yes ↔ applies u f=true ∧ entitlement v f t=some .yes := by
    cases a : applies u f <;> cases e : entitlement v f t <;>
      simp [consult,a,e]
  simp only [eq,anyLetter,applies_iff,filed,←post_iff]
  constructor
  · rintro ⟨h,n,c,s,z,j⟩
    exact ⟨n,c,s,z,h,j⟩
  rintro ⟨n,c,s,z,h,j⟩;exact ⟨h,n,c,s,z,j⟩

theorem contractOnly (v f n t cut s z) :
    file .contract v f n t cut=.ok (some (s,z)) ↔
      (∃ a, f.price.event.cause=.agreement a) ∧ Net v f n t cut s z := by
  simp [filed]

theorem outside (f v t n cut) :
    consult .contract v f t=.error .otherBasis ↔
     file .contract v f n t cut=.error .otherBasis := by
  cases a : applies .contract f <;> cases e : entitlement v f t <;>
    cases j : acquire f.price t <;> simp [file,consult,a,e,j]
end Dogma.Offset.Triangle.ByAssignment
