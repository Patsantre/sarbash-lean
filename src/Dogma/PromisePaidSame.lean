import Dogma.PromisePaidRoute
set_option autoImplicit false
namespace Dogma.Personal.Routes.Choice.Settled
open Promise Transfer Transfer.Single Secondary.Means

theorem contract (c k v a d t e s n z) :
    (∃ xs, contractCase c k v a d t e=some xs ∧ Record.mk s (some n) (some z)∈xs) ↔
    (∃ rs, written c k v a=some rs ∧ (s,some n)∈rs) ∧
      collect (selected c s) k d t e n=some z := by
  simp only [contractCase,Option.map_eq_some']
  constructor
  · rintro ⟨_,⟨rs,h,rfl⟩,ok⟩
    obtain ⟨m,q⟩ := (member ..).mp ok
    exact ⟨⟨_,h,m⟩,q⟩
  rintro ⟨⟨rs,h,m⟩,q⟩
  exact ⟨_,⟨_,h,rfl⟩,(member ..).mpr ⟨m,q⟩⟩

theorem public (o id k v a d t e s n z) :
    (∃ xs, orderCase o id k v a d t e=some xs ∧ Record.mk s (some n) (some z)∈xs) ↔
    receipt o t e=true ∧ (∃ rs, legal o id k v a=some rs ∧ (s,some n)∈rs) ∧
      collect (selected (PublicPrice.cover o id) s) k d t e n=some z := by
  cases p : receipt o t e
  · simp [orderCase,p]
  simp only [orderCase,p,if_true,eq_self,true_and,Option.map_eq_some']
  constructor
  · rintro ⟨_,⟨rs,h,rfl⟩,ok⟩
    obtain ⟨m,q⟩ := (member ..).mp ok
    exact ⟨⟨_,h,m⟩,q⟩
  rintro ⟨⟨rs,h,m⟩,q⟩
  exact ⟨_,⟨_,h,rfl⟩,(member ..).mpr ⟨m,q⟩⟩

theorem regular (c k d t e n z) (h : collect c k d t e n=some z) (s : c.guaranty.route=.solidary) :
    ∃ w, Single.process c k.debt d k.cut t e=some (w,z) ∧ w.excessP=0 := by
  obtain ⟨u,q,g,ok⟩ := (evidence ..).mp h
  simp only [confirmed,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq,and_assoc] at g
  obtain ⟨comp,dif,_,ord,valid,_,paid,bound,limit⟩ := g
  have time := ((Bool.and_eq_true ..).mp ord).1
  have stamp : k.cut.earlier e.time=true := by
    simp only [Tape.valid,Bool.and_eq_true,Single.post] at valid
    exact valid.1.1.2
  have thru : k.cut.through t=true := by
    rw [Moment.before_iff] at stamp
    rw [Moment.through_iff] at time ⊢
    omega
  have snap : Tape.window t [Single.post e]=[Single.post e] := by
    simp [Tape.window,Single.post,time]
  refine ⟨after k e u,(Single.trace ..).mpr ⟨ord,(Tape.permitted ..).mpr ?_,?_⟩,rfl⟩
  · refine ⟨u,q,s,comp,dif,thru,?_,?_,?_⟩
    · rw [snap]; exact .cons _ _ .nil (by simp)
    · rw [snap]; simp [valid]
    rw [Tape.posted,snap]
    refine .cons (y:=after k e u) ?_ (.nil _)
    exact ⟨e.what.units,Nat.le_trans paid limit,Nat.le_trans paid bound,Nat.le_refl _,.inr (.inr rfl),
      by simp [after,Tape.start];omega⟩
  exact (Transfer.together ..).mp ((title ..).mpr ok)
end Dogma.Personal.Routes.Choice.Settled
