import Dogma.PromiseCredited


set_option autoImplicit false
namespace Dogma.Personal.Routes.Choice.Settled.Credit
open Promise Transfer Transfer.Single Secondary.Means

structure Decision where
  source : Source
  bound : Option Nat
  document : Item Delivery
  effect : Option Effect
  deriving Repr, DecidableEq

def consider (c : Cover) (k : Packet) (d : Replacement.Attributes) (t : Moment)
    (e : Item Delivery) (x : Source × Option Nat) : Decision :=
  ⟨x.1,x.2,e,x.2.bind (resolve (selected c x.1) k d t e)⟩

def contractCase (c k v a d t e) :=
  (written c k v a).map (List.map (consider c k d t e))
def orderCase (o id k v a d t e) :=
  if receipt o t e then
    (legal o id k v a).map (List.map (consider (PublicPrice.cover o id) k d t e))
  else none

theorem member (c k d t e) (rs : List (Source × Option Nat)) (s n j z) :
    Decision.mk s (some n) j (some z)∈rs.map (consider c k d t e) ↔
      (s,some n)∈rs ∧ j=e ∧ resolve (selected c s) k d t e n=some z := by
  simp only [List.mem_map,consider,Decision.mk.injEq]
  constructor
  · rintro ⟨⟨s,m⟩,p,rfl,rfl,rfl,v⟩;exact ⟨p,rfl,v⟩
  rintro ⟨p,rfl,g⟩;exact ⟨_,p,rfl,rfl,rfl,g⟩

theorem written_iff (c k v a d t e s n j z) :
    (∃ xs, contractCase c k v a d t e=some xs ∧ Decision.mk s (some n) j (some z)∈xs) ↔
    (∃ rs, written c k v a=some rs ∧ (s,some n)∈rs) ∧ j=e ∧
      resolve (selected c s) k d t e n=some z := by
  simp only [contractCase,Option.map_eq_some']
  constructor
  · rintro ⟨_,⟨rs,h,rfl⟩,ok⟩
    obtain ⟨m,q⟩ := (member ..).mp ok
    exact ⟨⟨_,h,m⟩,q⟩
  rintro ⟨⟨rs,h,m⟩,q⟩
  exact ⟨_,⟨_,h,rfl⟩,(member ..).mpr ⟨m,q⟩⟩

theorem public_iff (o id k v a d t e s n j z) :
    (∃ xs, orderCase o id k v a d t e=some xs ∧ Decision.mk s (some n) j (some z)∈xs) ↔
    receipt o t e=true ∧ (∃ rs, legal o id k v a=some rs ∧ (s,some n)∈rs) ∧ j=e ∧
      resolve (selected (PublicPrice.cover o id) s) k d t e n=some z := by
  cases p : receipt o t e
  · simp [orderCase,p]
  simp only [orderCase,p,if_true,eq_self,true_and,Option.map_eq_some']
  constructor
  · rintro ⟨_,⟨rs,h,rfl⟩,ok⟩
    obtain ⟨m,q⟩ := (member ..).mp ok
    exact ⟨⟨_,h,m⟩,q⟩
  rintro ⟨⟨rs,h,m⟩,q⟩
  exact ⟨_,⟨_,h,rfl⟩,(member ..).mpr ⟨m,q⟩⟩

theorem regular (c k d t e n z) (h : resolve c k d t e n=some z)
    (s : c.guaranty.route=.solidary) (initial : dueNow .regular .uncovered c k=some n) :
    ∃ w, Single.process c k.debt d k.cut t e=some (w,z.title) ∧ w.excessP=z.excess := by
  obtain ⟨u,q,g,ok,ex⟩ := (correct ..).mp h
  simp [dueNow,q] at initial
  subst n
  simp only [confirmed,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq,and_assoc] at g
  obtain ⟨comp,dif,_,ord,v,positive,_,_,le⟩ := g
  have time : e.time.through t=true := ((Bool.and_eq_true ..).mp ord).1
  have valid : Tape.valid c k.debt u k.cut (Single.post e)=true := by
    simp only [Tape.valid,Tape.addressed,Single.post,portion,Bool.and_eq_true,Bond.direct,decide_eq_true_eq] at v ⊢
    exact ⟨v.1,v.2.1,by change 0<min u.qty e.what.units at positive;omega⟩
  have stamp : k.cut.earlier e.time=true := by
    simp only [Tape.valid,Bool.and_eq_true,Single.post] at valid
    exact valid.1.1.2
  have thru : k.cut.through t=true := by
    rw [Moment.before_iff] at stamp
    rw [Moment.through_iff] at time ⊢
    omega
  have snap : Tape.window t [Single.post e]=[Single.post e] := by
    simp [Tape.window,Single.post,time]
  let w := {after k (portion e u.qty) u with excessP:=z.excess}
  refine ⟨w,(Single.trace ..).mpr ⟨ord,(Tape.permitted ..).mpr ?_,ok⟩,rfl⟩
  refine ⟨u,q,s,comp,dif,thru,?_,?_,?_⟩
  · rw [snap]; exact .cons _ _ .nil (by simp)
  · rw [snap]; simp [valid]
  rw [Tape.posted,snap]
  refine .cons (y:=w) ?_ (.nil _)
  refine ⟨min u.qty e.what.units,Nat.le_trans (Nat.min_le_left ..) le,Nat.min_le_left ..,
    Nat.min_le_right ..,Or.inr ?_,?_⟩
  · by_cases g : u.qty≤e.what.units
    · exact Or.inl (Nat.min_eq_left g)
    exact Or.inr (Nat.min_eq_right (by omega))
  simp only [Tape.start,w,after,portion,true_and]
  omega

end Dogma.Personal.Routes.Choice.Settled.Credit
