import Dogma.RecourseFraction


set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction.Risk

def usable (f : Entry) (w : Failure) :=
  readyAt f && f.terms==.ordinary && w.ended && decide (w.failed∈ids f) &&
    w.failed != f.payer && decide (w.paid*(ids f).length≤f.b.file.face)

def Good (f : Entry) (w : Failure) :=
  Basis f ∧ f.terms=.ordinary ∧ w.ended=true ∧ w.failed∈ids f ∧
    w.failed≠f.payer ∧ w.paid*(ids f).length≤f.b.file.face

theorem condition (f w) : usable f w=true ↔ Good f w := by
  simp [usable,Fraction.usable,Good,and_assoc]

def left (f : Entry) (w : Failure) :=
  (others w.failed (equalTable (ids f) 1)).map Prod.fst
def extra (f : Entry) (w : Failure) :=
  Ratio.mk (f.b.file.face-w.paid*(ids f).length) ((ids f).length*(left f w).length)
def finalShare (f : Entry) (w : Failure) :=
  Ratio.mk (f.b.file.face-w.paid) (left f w).length
def burden (f : Entry) (w : Failure) (p : Person) :=
  if usable f w && decide (p∈left f w) then some (finalShare f w) else none
def claim (f : Entry) (w : Failure) (p : Person) :=
  if p=f.payer then none else burden f w p

theorem membership (f w p) : p∈left f w ↔ p∈ids f ∧ p≠w.failed := by
  simp only [left,others,List.mem_map,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨y,⟨a,n⟩,rfl⟩
    exact ⟨(computed (ids f) 1).1 ▸ List.mem_map.mpr ⟨y,a,rfl⟩,n⟩
  · rintro ⟨m,d⟩
    rw [←(computed (ids f) 1).1] at m
    obtain ⟨y,a,rfl⟩ := List.mem_map.mp m
    exact ⟨y,⟨a,d⟩,rfl⟩

theorem survivors {f w} (h : Good f w) :
    (left f w).length+1=(ids f).length ∧ 0<(left f w).length ∧ f.payer∈left f w := by
  obtain ⟨⟨_,r,m,_⟩,_,_,p,d,_⟩ := h
  have g : Many.Distinct ((equalTable (ids f) 1).map Prod.fst) := by
    rw [(computed ..).1];exact r.1.1
  have a := count _ w.failed g (by rw [(computed ..).1];exact p)
  have k := (membership f w f.payer).mpr ⟨m,Ne.symm d⟩
  have pos : 0<(left f w).length := by
    cases e : left f w with
    | nil => rw [e] at k; contradiction
    | cons a xs => exact Nat.zero_lt_succ _
  refine ⟨?_,pos,k⟩
  simpa only [left,List.length_map,equalTable] using a

theorem shares (f w p q) : burden f w p=some q ↔
    Good f w ∧ p∈ids f ∧ p≠w.failed ∧ q=finalShare f w := by
  have a : (usable f w && decide (p∈left f w))=true ↔
      Good f w ∧ p∈ids f ∧ p≠w.failed := by simp [condition,membership]
  unfold burden
  split
  · rename_i h
    obtain ⟨b,m,n⟩ := a.mp h
    simp [b,m,n,eq_comm]
  · rename_i h
    simp only [a] at h
    constructor
    · intro z;contradiction
    exact fun ⟨b,m,n,_⟩ => h ⟨b,m,n⟩

theorem exclusion (f w p q) : claim f w p=some q ↔
    p≠f.payer ∧ Good f w ∧ p∈ids f ∧ p≠w.failed ∧ q=finalShare f w := by
  by_cases m : p=f.payer <;> simp [claim,m,shares]

theorem combined (t x n m : Nat) (size : m+1=n) (le : x*n≤t) :
    t*m+(t-x*n)=(t-x)*n ∧ t-x+x=t := by
  subst n
  have k : x≤t := by
    rw [Nat.mul_succ] at le
    exact Nat.le_trans (Nat.le_add_left ..) le
  rw [Nat.mul_sub_right_distrib,Nat.mul_succ t,Nat.add_sub_assoc le,Nat.sub_add_cancel k]
  exact ⟨rfl,rfl⟩

theorem balance {f w} (h : Good f w) :
    burden f w f.payer=some (finalShare f w) ∧ claim f w f.payer=none ∧
    (extra f w).count=(share f).count*(finalShare f w).count ∧ 0<(extra f w).count ∧
    (share f).total*(finalShare f w).count+(extra f w).total=
      (finalShare f w).total*(share f).count ∧
    (finalShare f w).total+w.paid=f.b.file.face := by
  obtain ⟨l,p,q⟩ := survivors h
  have n : 0<(ids f).length := by omega
  exact ⟨(shares ..).mpr ⟨h,((membership ..).mp q).1,((membership ..).mp q).2,rfl⟩,
    by simp [claim],rfl,Nat.mul_pos n p,combined _ _ _ _ l h.2.2.2.2.2⟩
end Dogma.Plural.ShareBack.Fraction.Risk
