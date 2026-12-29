import Dogma.AnalogyAllocation
set_option autoImplicit false
namespace Dogma.Priority.LastStep.Allocation
def options (d : File) (m : Matter) (rs : List Reason) :=
  if start d m then (choices.map (duty m)).filter fun b => supported m b rs else []

theorem possible (d m rs b) : b ∈ options d m rs ↔
    d.duty=m.original ∧ d.kind=.supply ∧ d.duty.conduct=.doAct ∧
    d.duty.debtor≠d.duty.creditor ∧ d.duty.key≠m.newKey ∧
    0<m.quantity ∧ 0<m.expense ∧ ordinary (d.law (.other m.issue)) ∧
    (d.law (.other m.issue)).similar=.missing ∧
    (∃ a, duty m a=b) ∧ Grounds m b rs := by
  have all (a : Way) : a ∈ choices := by cases a <;> simp [choices]
  have h : b ∈ options d m rs ↔
      start d m=true ∧ (∃ a, duty m a=b) ∧ Grounds m b rs := by
    cases e : start d m <;> simp [options,e,List.mem_filter,List.mem_map,support,all]
  rw [h,door]
  simp only [and_assoc]

def paired (d : File) (m : Matter) (rs : List Reason) :=
  (options d m rs).map fun b => (b,b.answer)

theorem parties (d m rs b q) :
    (b,q) ∈ paired d m rs ↔ b ∈ options d m rs ∧ q=b.answer := by
  simp only [paired,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a,p,rfl,rfl⟩
    exact ⟨p,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨b,p,rfl,rfl⟩

theorem neverSkip {d m rs b} (p : b ∈ options d m rs) :
    (d.law (.other m.issue)).similar=.missing ∧
    (∀ f, ∃ z ∈ rs, z.source=m ∧ z.position=b ∧ z.factor=f ∧ z.view=.yes) := by
  obtain ⟨_,_,_,_,_,_,_,_,k,_,h⟩ := (possible ..).mp p
  refine ⟨k,fun f => ?_⟩
  obtain ⟨z,l,x,y,a⟩ := (h f).1
  exact ⟨z,l,x,y,a,(h f).2 z l x y a⟩

theorem notImported (d : File) (m rs) (v : Issue → Finding) :
    options {d with law:=fun i => {d.law i with principles:=v i}} m rs =
    options d m rs := by rfl

theorem conflict (d m rs b) (z : Reason) (h : z ∈ rs) (a : z.source=m) (e : z.position=b)
    (g : z.view≠.yes) : b ∉ options d m rs := by
  intro p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,s⟩ := (possible ..).mp p
  exact g ((s z.factor).2 z h a e rfl)
end Dogma.Priority.LastStep.Allocation
