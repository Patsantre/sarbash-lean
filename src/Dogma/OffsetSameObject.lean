import Dogma.OffsetRoleTests
import Dogma.AssignmentPostingTests



set_option autoImplicit false
namespace Dogma.Offset
namespace CommonObject
def Shared (a b : Claim) :=
  (∃ u, a.b.object=.money u ∧ b.b.object=.money u) ∨
  (∃ u, a.b.object=.thing u ∧ b.b.object=.thing u ∧ a.fungible=true ∧ b.fungible=true)

theorem material_iff (a b) : sameKind a b=true ↔ Shared a b := by
  rw [kind_iff]
  constructor
  · rintro ⟨eq,⟨u,h⟩|⟨⟨u,h⟩,x,y⟩⟩
    · exact .inl ⟨u,h,eq.symm.trans h⟩
    · exact .inr ⟨u,h,eq.symm.trans h,x,y⟩
  · rintro (⟨u,h,w⟩|⟨u,h,w,x,y⟩)
    · exact ⟨h.trans w.symm,.inl ⟨u,h⟩⟩
    · exact ⟨h.trans w.symm,.inr ⟨⟨u,h⟩,x,y⟩⟩

theorem symmetric (a b) : sameKind a b=sameKind b a := by
  apply Bool.eq_iff_iff.mpr
  simp [material_iff,Shared,and_comm,and_assoc,and_left_comm]

theorem ordinary (v d t z) (hit : single v d t=some z) :
    Shared d.active d.passive ∧ Shared d.passive d.active := by
  obtain ⟨⟨_,_,a,b,_⟩,_⟩ := (one_iff ..).mp hit
  have k := (kind_iff ..).mpr ⟨a,b⟩
  exact ⟨(material_iff ..).mp k,(material_iff ..).mp ((symmetric ..).trans k)⟩

open Triangle Triangle.ByAssignment.Current
theorem assignment (f s) :
    Shared (material f s) f.counter ↔ Verified.Homogeneous f s := by
  rw [←material_iff,symmetric,Verified.homogeneous_iff]

theorem transfer (v r f n t cut s z) (h : Verified.report v r f n t cut=.ok (.posted s z)) :
    Shared f.counter (material f s) ∧ Shared (material f s) f.counter := by
  have k := (assignment f s).mpr (Verified.preserving h).1
  exact ⟨by rwa [←material_iff,symmetric,material_iff],k⟩
end CommonObject

namespace Register.Audit.Dates.Roles
open CommonObject

theorem everyNet (g m r p v w es d rows) (ok : review g m r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : l.action=.net i a b n) :
    ∃ f, r.acts i=some f ∧ a=f.d.active.b.key ∧ b=f.d.passive.b.key ∧
      Shared f.d.active f.d.passive ∧ Shared f.d.passive f.d.active := by
  obtain ⟨e,s,k,who,c,f,_,_,_,_,_,_,act,_,_,_,_,_,post,_⟩ :=
    trace _ _ _ _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ mem inside net
  obtain ⟨_,_,_,_,_,_,_,x,y,_⟩ := Mandate.authority _ _ _ _ _ _ _ _ _ _ post
  have eq : sameKind f.d.active f.d.passive=true := (kind_iff ..).mpr ⟨x,y⟩
  refine ⟨f,act,post.2.2.1,post.2.2.2.1,(material_iff ..).mp eq,?_⟩
  rwa [←material_iff,symmetric]

end Register.Audit.Dates.Roles
namespace CommonObject.Tests
open Hearing.Examples
open Triangle.ByAssignment.Current
open Triangle.ByAssignment.Current.Verified.Trial

def judge (o u : Object) (g h : Bool) :=
  let d := (swapObjects normal o u g h).d
  (sameKind d.active d.passive,sameKind d.passive d.active,
   (Sample.observe (goods o u g h)).toOption.bind id |>.isSome)

theorem units :
    judge (.money 1) (.money 1) false false=(true,true,true) ∧
    judge (.money 1) (.money 2) false false=(false,false,false) ∧
    judge (.thing 5) (.thing 5) true true=(true,true,true) ∧
    judge (.thing 5) (.thing 7) true true=(false,false,false) ∧
    judge (.thing 5) (.thing 5) false true=(false,false,false) ∧
    judge (.thing 5) (.thing 5) true false=(false,false,false) ∧
    judge (.work 8) (.work 8) true true=(false,false,false) ∧
    judge (.service 8) (.service 8) true true=(false,false,false) ∧
    judge (.help 8) (.help 8) true true=(false,false,false) := by
  repeat' first | apply And.intro | rfl
end CommonObject.Tests
end Dogma.Offset
