import Dogma.PluralMoment



set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Plural.External.Window
open Active

def zero : Moment := ⟨0,0⟩
def lower (t : Moment) : List Moment → Moment
  | [] => zero
  | x::xs => let y := lower t xs
             if x.through t && y.through x then x else y

theorem below (t xs) : (lower t xs).through t=true := by
  induction xs with
  | nil => simp [lower,zero,Moment.through_iff]; omega
  | cons x xs h =>
    simp only [lower]
    split
    · next m => exact (Bool.and_eq_true ..).mp m |>.1
    exact h

theorem greatest (t : Moment) (xs : List Moment) (y : Moment) (m : y∈xs) (u : y.through t=true) :
    y.through (lower t xs)=true := by
  induction xs with
  | nil => cases m
  | cons x xs h =>
    simp only [lower]
    have q : y=x ∨ y.through (lower t xs)=true :=
      (List.mem_cons.mp m).imp_right h
    split <;> simp only [Bool.and_eq_true,Moment.through_iff] at * <;>
      rcases q with rfl|q <;> omega

theorem contained (t xs) : lower t xs=zero ∨ lower t xs∈xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs h =>
    simp only [lower]
    split
    · exact .inr (List.mem_cons_self ..)
    exact h.imp_right (List.mem_cons_of_mem x)

theorem fixed (t xs) (m : t∈xs) : lower t xs=t := by
  have l := below t xs
  have r := greatest t xs t m (by simp [Moment.through])
  have s := Moment.total t (lower t xs)
  rcases s with s|s|s
  · simp only [Moment.through_iff,Moment.before_iff] at *;omega
  · exact s.symm
  simp only [Moment.through_iff,Moment.before_iff] at *;omega

theorem monotone (xs t u) (e : t.through u=true) :
    (lower t xs).through (lower u xs)=true := by
  rcases contained t xs with g|g
  · rw [g];simp [zero,Moment.through_iff];omega
  apply greatest _ _ _ g
  have l := below t xs
  simp only [Moment.through_iff] at *
  omega

def shift (xs : List Moment) (p : Letter) := {p with time:=lower p.time xs}

def cuts (a : FileAt) (ps : List Mail.Packet) (early : List Letter) :=
  zero :: a.due :: a.accelerated.toList ++
    (a.extensions.map Stay.untilTime) ++ ps.map (fun p => p.notice.time) ++
    ps.map (fun p => after p.untilDate) ++ early.map Item.time

def Adequate (a : FileAt) (ps : List Mail.Packet) (early : List Letter) (xs : List Moment) :=
  zero∈xs ∧ a.due∈xs ∧ (∀ u,a.accelerated=some u → u∈xs) ∧
    (∀ y∈a.extensions,y.untilTime∈xs) ∧
    (∀ p∈ps,p.notice.time∈xs ∧ after p.untilDate∈xs) ∧ (∀ e∈early,e.time∈xs)

theorem member {α} (x : α) (xs ys : List α) : x∈xs++ys ↔ x∈xs ∨ x∈ys := by
  induction xs <;> simp_all [or_assoc]

theorem sufficient (a ps es) : Adequate a ps es (cuts a ps es) := by
  simp only [Adequate,cuts,member,List.mem_cons,List.mem_map]
  refine ⟨by simp,by simp,?_,?_,?_,?_⟩
  · intro u p; simp [p]
  · intro y p;exact .inl (.inl (.inl (.inr ⟨y,p,rfl⟩)))
  · intro p m
    exact ⟨.inl (.inl (.inr ⟨p,m,rfl⟩)),.inl (.inr ⟨p,m,rfl⟩)⟩
  · intro e h;exact .inr ⟨e,h,rfl⟩

theorem preserved (a d k t xs ps es) (ok : Adequate a ps es xs) (h : late a d k t=false) :
    late a d k (lower t xs)=false := by
  rw [←Bool.not_eq_true,late_iff] at h ⊢
  rintro ⟨⟨s,m,w,u,i,b,p,g,z⟩,n⟩
  apply h
  have l := below t xs
  refine ⟨⟨s,m,w,u,i,b,p,?_,?_⟩,?_⟩
  · simp only [Moment.through_iff] at *;omega
  · by_cases r : s.untilTime.through t=true
    · have k := greatest _ _ _ (ok.2.2.2.1 s m) r
      simp only [Moment.through_iff,Moment.before_iff] at *;omega
    simp only [Moment.through_iff,Moment.before_iff] at *;omega
  · rintro ⟨t',a',v⟩
    exact n ⟨t',a',greatest _ _ _ (ok.2.2.1 t' a') v⟩
end Dogma.Plural.External.Window
