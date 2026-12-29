import Dogma.SeparateRequested
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)
open SecondLook (Primary Coherent)

namespace Scope
open Only (Part Rule)

structure Checked where
  record : View
  separately : List Finding
  combined : Bool

def one (i : Integrated.Request) (f : Frame) (s : Packet) (q : Question)
    (r : Rule) (ps : List Part) (a : List Rated × Bases.Finding) :=
  Checked.mk (showLine i f s q a.1 a.2) (ps.map (decidePart r a.2.course))
    (joined r a.2.course ps)

def inspect (v i s q r ps) :=
  (study v i s q).2.map fun w =>
    let rows := w.acceptable.map (one i w.sheet s q r ps)
    (w.sheet,rows,Dogma.Evidence.conclude rows Checked.combined)



theorem decisions (v i s q r ps f a) :
    (∃ rs e, inspect v i s q r ps = some (f,rs,e) ∧ a ∈ rs) ↔
    ∃ ys u, Published v i s q f ys u ∧ a = one i f s q r ps (ys,u) := by
  simp only [inspect,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,⟨w,t,rfl,rfl,rfl⟩,g⟩
    obtain ⟨⟨ys,u⟩,m,rfl⟩ := List.mem_map.mp g
    exact ⟨ys,u,⟨w,t,rfl,m⟩,rfl⟩
  · rintro ⟨ys,u,⟨w,t,rfl,m⟩,rfl⟩
    exact ⟨_,_,⟨w,t,rfl,rfl,rfl⟩,List.mem_map.mpr ⟨(ys,u),m,rfl⟩⟩

theorem admissible (v i s q r ps f rs e b)
    (h : inspect v i s q r ps = some (f,rs,e)) :
    e.allows b = true ↔
      ∃ ys u, Published v i s q f ys u ∧ (Permitted q s ys u.course ps ↔ b = true) := by
  have eval : e = Dogma.Evidence.conclude rs Checked.combined := by
    simp only [inspect,Option.map_eq_some',Prod.mk.injEq] at h
    obtain ⟨_,_,_,rfl,rfl⟩ := h
    rfl
  have mem (a) : a ∈ rs ↔
      ∃ ys u, Published v i s q f ys u ∧ a = one i f s q r ps (ys,u) := by
    rw [←decisions,h]
    simp
  rw [eval,Dogma.Evidence.conclude_iff]
  constructor
  · rintro ⟨a,m,t⟩
    obtain ⟨ys,u,g,rfl⟩ := (mem a).mp m
    exact ⟨ys,u,g,(allowed g r ps).symm.trans (Bool.eq_iff_iff.mp t)⟩
  · rintro ⟨ys,u,g,j⟩
    exact ⟨_,(mem _).mpr ⟨ys,u,g,rfl⟩,Bool.eq_iff_iff.mpr ((allowed g r ps).trans j)⟩

theorem singleSource {v i s q f ys u} (m : Published v i s q f ys u) (r ps)
    (j : joined r u.course ps = true) (p t : Part) (k : p.origin=t.origin)
    (a b c : List Part) (parts : ps = a ++ p :: (b ++ t :: c)) :
    ∃ y n, rows u.course p.origin = [y] ∧
      Cause y.history.file q.plan.trigger y.history.e.claim.limit n ∧
      y.history.returned + p.amount + t.amount ≤ n := by
  subst ps
  have p0 : p ∈ a ++ p :: (b ++ t :: c) := List.mem_append_of_mem_right a (.head _)
  obtain ⟨y,n,g,_,_,law,x⟩ := bound m r _ j p p0
  refine ⟨y,n,g,law,?_⟩
  simp only [Only.add,Only.total,k,if_true] at x
  omega
end Scope

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
