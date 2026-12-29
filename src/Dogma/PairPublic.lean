import Dogma.PairSafety
set_option autoImplicit false

namespace Dogma.Public
open Repeat Repeat.Common Revision Integrated

def paired (i : Integrated.Request) (v : Policy) (f : Pair.Case) :=
  Pair.examine i v f




theorem twoExpenses (i f d) (ok : paired i strict f=some d) :
    ∃ z π pick left right,
      evaluate (.prior i strict)=.ok z ∧
      PlanCheck.Compatible z.answer π ∧ PlanCheck.Across i.input z.answer π ∧
      Integrated.Supports z.answer pick ∧
      evaluate (.common i strict (Pair.attach f f.first) f.plan)=.ok (.ok left) ∧
      evaluate (.common i strict (Pair.attach f f.second) f.plan)=.ok (.ok right) ∧
      left.history=d.a ∧ right.history=d.b ∧
      ∀ x y, (x,y) ∈ d.both ↔
        x ∈ left.answers ∧ y ∈ right.answers ∧ Pair.compatible f d.a d.b x y=true := by
  obtain ⟨z,r,k,⟨l,a⟩,⟨t,b⟩,_,_,j⟩ := (Pair.examine_iff ..).mp ok
  have good := Integrated.graph.mpr
    (show Integrated.Recorded i z ∧ z.passes strict=true from ⟨r,k⟩)
  have plan : z.hasPlan=true := by
    simp [Integrated.Report.passes,strict] at k; exact k.1.1
  obtain ⟨π,p,h,v,s⟩ := (Integrated.common_plan good).mp plan
  refine ⟨z,π,p,⟨d.a,_,rows d.a f.plan⟩,⟨d.b,_,rows d.b f.plan⟩,good,h,v,s,
    (oneHistory ..).mpr ⟨z,_,r,k,l,a,rfl,rfl⟩,
    (oneHistory ..).mpr ⟨z,_,r,k,t,b,rfl,rfl⟩,rfl,rfl,?_⟩
  intro x y
  rw [j]
  simp only [Pair.joined,Joint.collect,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨u,hh,w,⟨hk,g⟩,rfl,rfl⟩
    exact ⟨hh,hk,g⟩
  rintro ⟨hh,hk,g⟩
  exact ⟨x,hh,y,⟨hk,g⟩,rfl,rfl⟩
end Dogma.Public
