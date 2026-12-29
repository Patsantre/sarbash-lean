import Dogma.InternalJournal

set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Internal
def Same (a b : File) :=
  a.complete=b.complete ∧ a.nature=b.nature ∧
  ∀ p v, v∈gather p a.contracts ↔ v∈gather p b.contracts

theorem equivalence (x t a b) (h : Same a b) :
    agreement x t a=agreement x t b := by
  have v (p i) : Sheet t a p i ↔ Sheet t b p i := by
    rw [←fromSheet,←fromSheet]
    simp only [Voted,united,h.2.2]
  have d : (∃ p, Deal x t a p) ↔ ∃ p,Deal x t b p := by
    simp only [Deal,v]
  have empty (c : File) : (replacing x t c).isEmpty=true ↔ ¬∃ p, Deal x t c p := by
    have e : (∃ p,Deal x t c p) ↔ ∃ a,a∈replacing x t c := by
      simp only [matchPact]
      constructor
      · rintro ⟨p,g⟩
        obtain ⟨u,m,r,_⟩ := g.2.2.2.2.2.2.1
        exact ⟨u,m,r.symm ▸ g⟩
      exact fun ⟨u,_,g⟩ => ⟨_,g⟩
    rw [e]
    cases replacing x t c with
    | nil => simp [List.isEmpty]
    | cons u xs =>
      have g : ∃ m,m∈u::xs := ⟨u,by simp⟩
      rw [iff_true_intro g]
      simp [List.isEmpty]
  have e : (replacing x t a).isEmpty=(replacing x t b).isEmpty := by
    have u := (empty a).trans ((not_congr d).trans (empty b).symm)
    cases s : (replacing x t a).isEmpty <;> cases z : (replacing x t b).isEmpty <;> simp [s,z] at u ⊢
  simp only [agreement,e,h.1]

theorem identical (x t f b v y) (h : Same f.file b) :
    result x t f v=result x t {f with file:=b} v ∧
    inquire x t f v y=inquire x t {f with file:=b} v y := by
  simp only [result,inquire,reasons,supports,equivalence x t _ _ h,h.2.1,and_self]

def add (a : File) (xs : List Agreement) := {a with contracts:=xs++a.contracts}

theorem separate (a p r s) :
    Same (add a [⟨p,r++s⟩]) (add a [⟨p,r⟩,⟨p,s⟩]) := by
  refine ⟨rfl,rfl,?_⟩
  intro q v
  by_cases h : p=q <;> simp [add,gather,h,combined,or_assoc]

theorem copies (a c) :
    Same (add a [c]) (add a [c,c]) := by
  refine ⟨rfl,rfl,?_⟩
  intro q v
  by_cases h : c.paper=q <;> simp [add,gather,h,combined,←or_assoc]

theorem reverse (a c d) :
    Same (add a [c,d]) (add a [d,c]) := by
  refine ⟨rfl,rfl,?_⟩
  intro q v
  by_cases h : c.paper=q <;> by_cases u : d.paper=q <;>
    simp [add,gather,h,u,combined,or_comm,or_left_comm,or_assoc]
end Dogma.Assumption.Takeover.Internal
