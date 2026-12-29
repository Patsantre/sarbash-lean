import Dogma.ActiveDivision
set_option autoImplicit false
namespace Dogma.Plural.Active.Division
open ShareBack (byPerson others)

def part (r : Receipt) (p : Person) : Option Ratio := do
  let z ← ledger r
  let n ← find z.rows p
  some ⟨n,z.scale⟩
def claim (r : Receipt) (p : Person) :=
  if r.p=p then none else part r p

theorem share (r p y) :
    part r p=some y ↔
      ∃ z,ledger r=some z ∧ (p,y.total)∈z.rows ∧ y.count=z.scale := by
  have e (z : Sheet) (g : ledger r=some z) :
      find z.rows p=some y.total ↔ (p,y.total)∈z.rows :=
    find_iff _ _ _ (specification ((ledger_iff ..).mp g).2).2.2.2
  simp only [part,bind,Option.bind_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨z,h,n,x,rfl⟩
    exact ⟨z,h,(find_iff _ _ _ (specification ((ledger_iff ..).mp h).2).2.2.2).mp x,rfl⟩
  rintro ⟨z,h,m,q⟩
  exact ⟨z,h,_,(e z h).mpr m,by rw [←q]⟩

theorem due (r p y) : claim r p=some y ↔ p≠r.p ∧ part r p=some y := by
  by_cases h : r.p=p
  · subst p;simp [claim]
  simp [claim,h,Ne.symm h]

theorem normal (r : Receipt) (p y)
    (k : source r.method r.stakes r.terms=some none) :
    part r p=some y ↔ Entire r ∧ p∈(file r).group.holders.ids ∧
      y.total=(file r).face ∧ y.count=(file r).group.holders.ids.length := by
  have frame (a : Entire r) : Frame (file r) := by
    obtain ⟨_,_,_,z,u,_⟩ := a
    exact ((JointDuty.determined_iff ..).mp ((evaluate_iff ..).mp u).1.1).1
  rw [share]
  constructor
  · rintro ⟨z,h,m,n⟩
    obtain ⟨a,_,⟨_,rfl⟩|⟨_,_,g,_⟩⟩ := (ledger_iff ..).mp h
    · simp [ordinary,equalTable] at m
      obtain ⟨_,i,rfl,q⟩ := m
      exact ⟨a,i,q.symm,n⟩
    simp [k] at g
  rintro ⟨a,m,w,n⟩
  exact ⟨_,(ledger_iff ..).mpr ⟨a,frame a,Or.inl ⟨k,rfl⟩⟩,by simp [ordinary,equalTable,m,w],n⟩

theorem allOthers {r z} (h : ledger r=some z) :
    (∀ p,(∃ y,claim r p=some y) ↔ p∈(file r).group.holders.ids ∧ p≠r.p) ∧
    claim r r.p=none ∧ part r r.p=some ⟨byPerson r.p z.rows,z.scale⟩ ∧
    byPerson r.p z.rows+sum (others r.p z.rows)=(file r).face*z.scale ∧
    (∀ p y,claim r p=some y → y.count=z.scale ∧ (p,y.total)∈others r.p z.rows) := by
  obtain ⟨w,e⟩ := (ledger_iff ..).mp h
  obtain ⟨_,k,x,j⟩ := specification e
  have atRow (p : Person) (y : Ratio) :
      part r p=some y ↔ (p,y.total)∈z.rows ∧ y.count=z.scale := by simp [share,h]
  refine ⟨?_,by simp [claim],(atRow ..).mpr ⟨ShareBack.oneEntry _ _ j (k.symm ▸ w.2.2.1),rfl⟩,
    (ShareBack.portions ..).trans x,?_⟩
  · intro p
    constructor
    · rintro ⟨y,g⟩
      obtain ⟨n,b⟩ := (due ..).mp g
      exact ⟨k ▸ List.mem_map.mpr ⟨(p,y.total),((atRow ..).mp b).1,rfl⟩,n⟩
    rintro ⟨m,n⟩
    exact ⟨⟨_,z.scale⟩,(due ..).mpr ⟨n,(atRow ..).mpr
      ⟨ShareBack.oneEntry _ _ j (k.symm ▸ m),rfl⟩⟩⟩
  intro p y g
  obtain ⟨n,b⟩ := (due ..).mp g
  have q := (atRow ..).mp b
  exact ⟨q.2,List.mem_filter.mpr ⟨q.1,(bne_iff_ne ..).mpr n⟩⟩
end Dogma.Plural.Active.Division
