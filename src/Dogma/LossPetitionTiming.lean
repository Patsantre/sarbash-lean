import Dogma.LossOnePetition
set_option autoImplicit false
namespace Dogma.Personal.End.General.Damages.Pleading

theorem common {x v r ps n m} (h : cash x v r ps=some (n,m)) (pos : 0<n) :
    ∃ p ∈ ps, Allowed x p v ∧ p.original=x.security.original.key ∧
      p.paper.debt=x.loss.id ∧ p.original≠p.paper.debt ∧
      addressed x.security.surety (origin p)=true ∧
      addressed (monetary x).surety p.paper=true ∧ timely r (cut x) p.paper=true ∧
      p.paper.lo < min p.paper.hi x.security.surety.cap := by
  obtain ⟨p,hp,old,_,key,_,_,a,t,j,l,u,c,_⟩ := application _ _ _ _ _ _ h pos
  obtain ⟨mem,allow⟩ := List.mem_filter.mp hp
  obtain ⟨check,g,⟨⟨k,y⟩,d⟩,_⟩ := (cash_iff ..).mp h
  have link := ((Filing.docket_iff ..).mp d).1.2.1.1
  simp only [matching,Bool.and_eq_true,beq_iff_eq,and_assoc] at check
  have diff : p.original ≠ p.paper.debt := by
    rw [old,key,←check.2.2.2.2.1]
    exact Ne.symm g.2.2.1
  have target : addressed x.security.surety (origin p)=true := by
    simp only [addressed,monetary,Bool.and_eq_true,beq_iff_eq,and_assoc] at a
    simp only [addressed,origin,Bool.and_eq_true,beq_iff_eq,and_assoc]
    exact ⟨old.trans link,a.2⟩
  exact ⟨p,mem,(use_iff ..).mp allow,old,key,diff,target,a,t,
    Nat.lt_min.mpr ⟨Nat.lt_of_le_of_lt l u,Nat.lt_of_le_of_lt l c⟩⟩

theorem aligned {x v r ps n m} (h : cash x v r ps=some (n,m)) (pos : 0<n) :
    ∃ units, read x v r ps=(some (units,true),some (n,m)) := by
  obtain ⟨p,mem,_,_,_,_,a,_,tm,l⟩ := common h pos
  have q : Filing.presented x.security.surety r (cut x) (ps.map origin)=true := by
    rw [Filing.presented,List.any_eq_true]
    refine ⟨origin p,List.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
    have u : timely r (cut x) (origin p)=true := tm
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc]
    exact ⟨a,u,l⟩
  obtain ⟨_,_,⟨⟨k,y⟩,d⟩,_⟩ := (cash_iff ..).mp h
  obtain ⟨f,g,i,e,j,money,_⟩ := (Filing.docket_iff ..).mp d
  exact ⟨k,Prod.ext ((Filing.docket_iff ..).mpr ⟨f,g,i,e,j,money,q⟩) h⟩

theorem inForce {x r ps n m} (h : cash x .effective r ps=some (n,m)) (pos : 0<n) :
    ∃ p ∈ ps, x.terms.guaranty.effectiveFrom≤p.paper.sent.day ∧
      x.terms.signed.through p.paper.sent=true ∧
      x.terms.guaranty.activeOn p.paper.sent.day=true ∧
      addressed x.security.surety (origin p)=true ∧ timely r (cut x) p.paper=true := by
  obtain ⟨p,mem,allow,_,_,_,a,_,tm,_⟩ := common h pos
  rw [Allowed] at allow
  obtain ⟨_,_,signed,_,date,_,active,_⟩ := allow.1
  exact ⟨p,mem,date,signed,active,a,tm⟩

theorem notYet {x r ps n m} (h : cash x .effective r ps=some (n,m))
    (late : ∀ p ∈ ps, p.paper.sent.day<x.terms.guaranty.effectiveFrom) : n=0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨p,mem,t,_⟩ := inForce h pos
  exact Nat.not_lt_of_ge t (late p mem)

end Dogma.Personal.End.General.Damages.Pleading
