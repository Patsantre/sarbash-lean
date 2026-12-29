import Dogma.ShiftDocket




set_option autoImplicit false
namespace Dogma.Injury.Preparation.Shift
open Production (Pact Asset Slot accessible use)
open Plant (Order Link record)

def basis (f : Case) (s : Sample) :=
  let xs := received f
  xs.all (fun n => n.time.through s.assessed && n.effect != .undermines) &&
  xs.any (fun n => n.effect == .supports)

def Backed (f : Case) (s : Sample) :=
  (∀ n ∈ received f, n.time.through s.assessed=true ∧ n.effect≠.undermines) ∧
  ∃ n ∈ received f, n.effect=.supports

theorem basis_iff (f s) : basis f s=true ↔ Backed f s := by
  simp [basis,Backed,List.all_eq_true,List.any_eq_true]

def evidenced (f : Case) (s : Sample) :=
  if basis f s then stronger f s else none

theorem increase (f s) : evidenced f s=some true ↔
    Backed f s ∧ Fits f s ∧ losses s.worlds < gains s.worlds := by
  simp [evidenced,Defects.if_result,basis_iff,strengthens]

theorem noIncrease (f s) : evidenced f s=some false ↔
    Backed f s ∧ Fits f s ∧ gains s.worlds ≤ losses s.worlds := by
  simp [evidenced,Defects.if_result,basis_iff,otherwise]

theorem excluded {f : Case} {s : Sample} {n : Note} (r : n ∈ received f)
    (bad : n.effect=.undermines ∨ n.time.through s.assessed=false) :
    evidenced f s=none := by
  have e : basis f s ≠ true := by
    intro ok
    obtain ⟨a,b⟩ := ((basis_iff ..).mp ok).1 _ r
    rcases bad with u|u
    · exact b u
    · simp [u] at a
  simp [evidenced,e]

def compare (f : Case) (p : Order) (ls : List Link) (fs : List Finding) (s : Sample) :=
  (assess f p ls fs).map fun x => (x,evidenced f s)

theorem linked (f p ls fs s ns n) :
    compare f p ls fs s=some ((ns,some n),some true) ↔
      Complete f p ls fs ∧ received f=ns ∧ Production.Supply.atDate p=some n ∧
        Backed f s ∧ Fits f s ∧ wins false s.worlds < wins true s.worlds := by
  simp [compare,Option.map_eq_some,increase,improved,and_assoc]
  constructor
  · rintro ⟨_,a,rfl,b,c,d⟩
    obtain ⟨w,x,y⟩ := (assess_iff ..).mp a
    exact ⟨w,x,y,b,c,d⟩
  · rintro ⟨w,x,y,b,c,d⟩
    exact ⟨_,(assess_iff ..).mpr ⟨w,x,y⟩,rfl,b,c,d⟩

theorem inStudy (f p ls fs s ns n d i)
    (ok : compare f p ls fs s=some ((ns,some n),some true))
    (mode : p.missing=.material i) (lost : Production.Supply.atDate (without p d)≠some n) :
    ∃ l ∈ ls, l.deed=d ∧ record p d l.id ∈ s.bundle ∧
      ∃ a ∈ fs, a.deed=d ∧ a.note ∈ ns ∧ a.note.action=record p d l.id ∧
        a.note.reasons≠[] ∧ a.note.time.through s.assessed=true ∧ a.note.effect≠.undermines := by
  obtain ⟨c,r,e,b,u,_⟩ := (linked ..).mp ok
  obtain ⟨l,j,v,a,k,z,g,h,w,_⟩ := indispensable _ _ _ _ _ _ _ _ ((assess_iff ..).mpr
    ⟨c,r,e⟩) mode lost
  have mem : a.note ∈ received f := r.symm ▸ g
  exact ⟨l,j,v,(sameActions f s u _).mpr ⟨a.note,mem,h⟩,a,k,z,g,h,w,b.1 a.note mem⟩
end Dogma.Injury.Preparation.Shift
