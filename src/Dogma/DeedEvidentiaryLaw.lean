import Dogma.DeedRecord
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Cession.Bargains.Deed
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain
open PriceTime

theorem hasTitle (b q y z) (e : evaluate b q y=some z) :
    extract b q.cut q.seen q.path=some z.sheet ∧ z.pos ∈ z.sheet.positions ∧
    z.pos.right=q.id ∧ z.pos.stage=.identified z.which z.moved ∧
    z.pos.finding=some .passed ∧ UpTo z.signed z.moved ∧ UpTo z.moved q.cut := by
  obtain ⟨h,_,_,key,m,f,_,p,t,_⟩ := (evaluate_iff ..).mp e
  have j : z.pos ∈ z.sheet.positions.filter (fun u => u.right==q.id) :=
    key.symm ▸ List.mem_cons_self _ _
  obtain ⟨a,g⟩ := List.mem_filter.mp j
  exact ⟨(extract_iff ..).mpr h,a,eq_of_beq g,m,f,p,t⟩

theorem both (b q y z) (e : evaluate b q y=some z) :
    let c := b.contract
    let marks := b.facts.declarations
    let fromTime := floor q (boundary z.signed z.moved y)
    ∃ p r, Said c marks q.doc q.id q.cut fromTime c.assignor c.assignee p ∧
      Said c marks q.doc q.id q.cut fromTime c.assignee c.assignor r ∧
      Future.later p r=z.deed ∧ UpTo z.deed q.cut := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨p,r,h,g,k⟩,_⟩ := (evaluate_iff ..).mp e
  refine ⟨p,r,h.1,g.1,k,?_⟩
  rw [←k,Future.later]
  split
  · exact g.1.2.1
  exact h.1.2.1

theorem distinct (b q z w) (a : evaluate b q .condition=some z)
    (e : evaluate b q .confirms=some w) : False := by
  obtain ⟨h,_,_,i,_,_,⟨_,k⟩,_⟩ := (evaluate_iff ..).mp a
  obtain ⟨g,_,_,j,_,_,m,_⟩ := (evaluate_iff ..).mp e
  have same := Option.some.inj (((extract_iff ..).mpr h).symm.trans ((extract_iff ..).mpr g))
  rw [same,j] at i
  have eq := (List.cons.inj i).1
  rw [←eq] at k
  rcases m with m|m <;> rw [m] at k <;> contradiction

theorem earlierTransfer (b q z) (e : evaluate b q .confirms=some z) :
    UpTo z.moved z.deed ∧ UpTo z.deed q.cut ∧
    (z.pos.instrument=some .contract ∨ z.pos.instrument=some .paidPrice) := by
  obtain ⟨_,_,_,_,_,_,k,_,_,_,_,t⟩ := (evaluate_iff ..).mp e
  obtain ⟨_,_,_,_,_,u⟩ := both _ _ _ _ e
  exact ⟨t,u,k⟩

theorem earlierDeed (b q z) (e : evaluate b q .condition=some z) :
    b.contract.closing=.separateAct q.doc ∧ z.pos.instrument=some .bilateralAct ∧
      UpTo z.signed z.deed ∧ UpTo z.deed z.moved := by
  obtain ⟨_,_,_,_,_,_,⟨a,k⟩,_,_,_,t,p⟩ := (evaluate_iff ..).mp e
  exact ⟨a,k,t,p⟩



theorem sameTransfer (b q u y w z r) (a : evaluate b q y=some z)
    (e : evaluate b u w=some r) (k : q.id=u.id) (d : q.cut=u.cut)
    (s : q.seen=u.seen) (path : q.path=u.path) :
    z.sheet=r.sheet ∧ z.pos=r.pos ∧ z.signed=r.signed ∧ z.moved=r.moved := by
  obtain ⟨h,_,g,i,m,_⟩ := (evaluate_iff ..).mp a
  obtain ⟨j,_,l,o,n,_⟩ := (evaluate_iff ..).mp e
  rw [d,s,path] at h
  have same := Option.some.inj (((extract_iff ..).mpr h).symm.trans ((extract_iff ..).mpr j))
  rw [same,k,o] at i
  have eq := (List.cons.inj i).1.symm
  rw [eq,n] at m
  rw [same,l] at g
  exact ⟨same,eq,(Bargain.Ground.binding.inj g).symm,(Future.Stage.identified.inj m).2.symm⟩

theorem price (b q z v) (e : evaluate b q .confirms=some z) (h : q.path=.price v) :
    ∃ r, calculate b q.cut q.seen v=some r ∧ r.sheet=z.sheet ∧
      Effect v r.sale.due q.cut r.sale.price r.sale.rows r.decision ∧
      (input b r.decision).atTime q.cut q.seen=.ok z.sheet ∧
      z.sheet.consideration=some (collected r.sale) := by
  have k := ((evaluate_iff ..).mp e).1
  rw [h] at k
  obtain ⟨r,ok,t⟩ := k
  exact ⟨r,(calculate_iff ..).mpr ok,t,ok.2.1,t ▸ ok.2.2.1,t ▸ ok.2.2.2.2⟩

theorem prior (b q z) (e : evaluate b q .condition=some z)
    (d : b.contract.mutual b.facts.declarations b.contract.document .contract q.cut =
      some z.signed) : Separate.observed q.view b q.id q.cut=some z.deed := by
  obtain ⟨_,⟨ne,_,law,judge,_⟩,_,_,_,_,⟨c,_⟩,_,_,j,t,_⟩ := (evaluate_iff ..).mp e
  have h : b.contract.mutual b.facts.declarations q.doc (.convey q.id) q.cut
      (floor q z.signed) = some z.deed := (mutual_iff ..).mpr j
  have ok : z.deed.before z.signed=false := t
  cases g : q.view <;> simp [floor,g] at h <;>
    simp [Separate.observed,c,d,ne,law,judge,h,ok,List.isEmpty,guard]

end Dogma.Cession.Bargains.Deed
