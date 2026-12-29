import Dogma.LossFraction
set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction.Risk

theorem scaled {u x n m v : Nat} (pos : 0<n) (bound : x*n≤u*n) :
    v*(n*m)=u*n-x*n ↔ v*m+x=u := by
  have le : x≤u := by
    apply Nat.le_of_not_gt
    intro h
    exact (Nat.not_lt.mpr bound) (Nat.mul_lt_mul_of_pos_right h pos)
  rw [Nat.mul_comm n m,←Nat.mul_assoc,←Nat.mul_sub_right_distrib]
  exact ⟨fun eq => by rw [Nat.mul_right_cancel pos eq,Nat.sub_add_cancel le],
    fun eq => by rw [←eq,Nat.add_sub_cancel]⟩

theorem table {f w u} (h : Good f w) (k : (share f).integer=some u) :
    Eligible (equalTable (ids f) u) f.payer w ∧
    byPerson w.failed (equalTable (ids f) u)=u := by
  obtain ⟨n,z⟩ := (integer_iff ..).mp k
  change u*(ids f).length=f.b.file.face at z
  obtain ⟨⟨_,r,m,_⟩,_,e,g,d,a⟩ := h
  rw [←z] at a
  have l : w.paid≤u := by
    apply Nat.le_of_not_gt
    intro bad
    exact (Nat.not_lt.mpr a) (Nat.mul_lt_mul_of_pos_right bad n)
  have s := (computed (ids f) u).1
  have pd : Many.Distinct ((equalTable (ids f) u).map Prod.fst) := by rw [s];exact r.1.1
  have mem : w.failed∈(equalTable (ids f) u).map Prod.fst := by rw [s];exact g
  have a := oneEntry _ _ pd mem
  obtain ⟨p,_,c⟩ := List.mem_map.mp a
  have x : byPerson w.failed (equalTable (ids f) u)=u := (Prod.mk.inj c).2.symm
  exact ⟨⟨pd,s.symm ▸ m,mem,Ne.symm d,e,by rw [x];exact l⟩,x⟩

theorem supplement_iff {f w u} (h : Good f w) (k : (share f).integer=some u) (v) :
    supplement (equalTable (ids f) u) f.payer w=some v ↔ (extra f w).integer=some v := by
  obtain ⟨r,p⟩ := table h k
  have a : 0<(ids f).length := Nat.zero_lt_succ _
  obtain ⟨l,pos,_⟩ := survivors h
  have z : u*(ids f).length=f.b.file.face := ((integer_iff ..).mp k).2
  have b := h.2.2.2.2.2
  rw [←z] at b
  have size : (equalTable (ids f) u).length-1=(left f w).length := by
    simp only [equalTable,List.length_map,←l,Nat.add_sub_cancel]
  rw [ShareBack.exact,integer_iff,p,size]
  simp only [r,pos,true_and,extra,Nat.mul_pos a pos,←z,scaled a b]

theorem increase {f w u v} (h : Good f w) (k : (share f).integer=some u)
    (i : (extra f w).integer=some v) : (finalShare f w).integer=some (u+v) := by
  obtain ⟨l,pos,_⟩ := survivors h
  obtain ⟨_,p⟩ := table h k
  have a := ((ShareBack.exact ..).mp ((supplement_iff h k v).mpr i)).2.2
  have z : u*(ids f).length=f.b.file.face := ((integer_iff ..).mp k).2
  have size : (equalTable (ids f) u).length-1=(left f w).length := by
    simp only [equalTable,List.length_map,←l,Nat.add_sub_cancel]
  rw [size,p] at a
  rw [←l,Nat.mul_succ] at z
  apply (integer_iff ..).mpr
  refine ⟨pos,?_⟩
  show (u+v)*(left f w).length=f.b.file.face-w.paid
  rw [Nat.add_mul,←z,←a,←Nat.add_assoc, Nat.add_sub_cancel]
end Dogma.Plural.ShareBack.Fraction.Risk
