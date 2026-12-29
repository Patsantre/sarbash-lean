import Dogma.LossAtClosing
set_option autoImplicit false
namespace Dogma.Personal.End.General.Damages
open Dogma.Redress

theorem once (x v r ps n m) :
    resolve x v r (ps++ps)=some (n,m) ↔ resolve x v r ps=some (n,m) := by
  have a (as bs : List Petition) : papers x v (as++bs) = papers x v as ++ papers x v bs := by
    unfold papers
    induction as with
    | nil => simp
    | cons p l ih =>
      cases h : relevant x v p <;> simp [List.filter,h,ih]
  rw [resolved,resolved,a]
  simp only [Permitted,Windup.Security.preserves]

theorem evidence (x v r ps n m) (h : resolve x v r ps=some (n,m)) :
    Fault.award .business .text x.facts (cut x) x.loss=some (duty x) ∧
    (∃ s, Promise.recover x.terms (claim x) (cut x)=some s ∧
      s.asset=.money x.loss.currency ∧ s.qty=min x.loss.units x.security.surety.cap) ∧
    (∀ p ∈ x.paid, x.loss.atTime.earlier p.time=true ∧
       p.time.earlier (cut x)=true ∧ Qualifies (duty x) p) := by
  obtain ⟨b,⟨a,c,d,e,f,g⟩,_,q,_⟩ := (resolved ..).mp h
  simp only [matching,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at b
  have s := (Promise.Natural.possible_iff ..).mpr ⟨e,f,g⟩
  obtain ⟨u,w⟩ := s
  refine ⟨(Fault.attach ..).mpr ⟨a,c,d,rfl⟩,⟨u,w,?_⟩,?_⟩
  · rw [((Promise.recover_iff ..).mp w).2.2]
    simp [Promise.amount,Promise.prepare,Promise.Natural.damage,b.1.2,b.1.1.2]
  · intro p l
    have i := q.2.1.2.2 p l
    exact ⟨b.2 p l,i.2,i.1⟩

theorem application (x v r ps n m) (h : resolve x v r ps=some (n,m)) (pos : 0<n) :
    ∃ p ∈ ps, p.original=x.security.original.key ∧ p.currency=x.loss.currency ∧
      p.paper.debt=x.loss.id ∧ x.loss.atTime.through p.paper.sent=true ∧
      (v=.liquidation ∨ Basis x p.paper.sent) ∧
      addressed (monetary x).surety p.paper=true ∧ timely r (cut x) p.paper=true ∧
      ∃ j, p.paper.lo≤j ∧ j<p.paper.hi ∧
        j<x.security.surety.cap ∧ Windup.Security.eligible (support (monetary x) (account x)) j=true := by
  have y := (resolved ..).mp h
  obtain ⟨_,j,l,w,c⟩ := (exception_iff ..).mp
    ⟨n,m,(evaluate_iff ..).mpr y.2.2.2,pos⟩
  rcases c with c|⟨_,d,mem,t⟩
  · contradiction
  obtain ⟨p,inp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,k⟩ := List.mem_filter.mp inp
  simp only [relevant,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,backed_iff] at k
  obtain ⟨a,b,e,f,g,o,z,u,s,t0,t1⟩ := t
  refine ⟨p,i,k.1.1.1.1,k.1.1.1.2,k.1.1.2,k.1.2,k.2,?_,?_,j,t0,t1,l,w⟩
  · simp only [addressed,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨a,b⟩,e⟩,f⟩,g⟩,o⟩,z⟩
  · simp only [timely,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
    exact ⟨u,s⟩

end Dogma.Personal.End.General.Damages
