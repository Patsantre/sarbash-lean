import Dogma.CessionAnswers
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Cession.Mail.Outcomes

theorem extendsStep (b k u x z) (p : Permitted b k x.time)
    (h : next b u.state x=some z) :
    ∃ v,stage b k u x=some v ∧ v.state=z := by
  cases x with
  | mk i d t a =>
    cases a with
    | pass m c y => simp only [stage,h];exact ⟨_,rfl,rfl⟩
    | pay w =>
      have e := orderedPayment _ _ _ _ _ _ _ _ p h
      simp only [next] at h
      split at h
      · contradiction
      next bad =>
        split at h
        · contradiction
        next g =>
          have a := (determined ..).mp (Bool.eq_false_iff.mpr g)
          have l := (chainDates ..).mpr a.1
          refine ⟨append u ⟨i,d,t,w⟩ (consume k u.state ⟨i,d,t,w⟩),?_,e.symm⟩
          simp only [stage,bad,l,Bool.not_true,Bool.or_false,if_false]

theorem extendsHistory (b p u s xs z) (h : History b s xs z)
    (g : u.state=s) (w : Consistent b p) :
    ∃ v,play b p (some u) xs=some v ∧ v.state=z := by
  induction h generalizing u with
  | empty => exact ⟨u,rfl,g⟩
  | add s v z x xs ok _ ih =>
    rw [←g] at ok
    obtain ⟨r,c,m⟩ := extendsStep b _ u x _ (w _) ok
    simp only [play,Option.bind,c]
    exact ih _ m

theorem previous (r b t xs z) (h : review r b t xs=some z) :
    answer r b t xs (fun u => some u.state)=some z := by
  obtain ⟨g,u⟩ := (checked ..).mp h
  refine (every ..).mpr ⟨g,fun p w => ?_⟩
  obtain ⟨v,c,a⟩ := extendsHistory b p ⟨_,[]⟩ _ _ _ u rfl w
  exact ⟨v,c,congrArg some a⟩

def recognized : List Credit → Nat
  | [] => 0
  | e::es => e.recognized+recognized es

theorem posted (es x) : recognized (es++[x])=recognized es+x.recognized := by
  induction es with
  | nil => simp [recognized]
  | cons e es ih => simp [recognized,ih,Nat.add_assoc]

def Lawful (r : Right) (u : Book) :=
  Holder.Agrees u.state ∧ assigned u.state=r.b.units ∧
    recognized u.log=u.state.toHolder+u.state.toOthers

theorem carries (r b k u x v) (e : Lawful r u) (h : stage b k u x=some v) :
    Lawful r v ∧ paid v.state=paid u.state+handed x.what := by
  obtain ⟨j,d,c⟩ := e
  cases x with
  | mk i a t y =>
    cases y with
    | pass m f g =>
      simp only [stage] at h
      obtain ⟨z,ok,rfl⟩ := Option.map_eq_some'.mp h
      clear h
      have h := ok
      obtain ⟨q,w⟩ := conservation _ _ _ _ h
      refine ⟨⟨Holder.keeps _ _ _ _ j h,q.trans d,?_⟩,w⟩
      simp only [next] at h
      split at h
      · contradiction
      split at h
      · obtain ⟨_,_,_,rfl⟩ := (step_iff ..).mp h
        exact c
      contradiction
    | pay w =>
      obtain ⟨_,_,q,g⟩ := receipt _ _ _ _ _ _ _ _ h
      have m := consume_same k u.state ⟨i,a,t,w⟩
      rw [Lawful,q,g,posted]
      refine ⟨⟨j,m.1.trans d,?_⟩,m.2⟩
      simp only [consume,c]
      split <;> omega

theorem missing (b p xs) : play b p none xs=none := by
  induction xs <;> simp_all [play,Option.bind]

theorem along (r b p u xs v) (e : Lawful r u) (g : play b p (some u) xs=some v) :
    Lawful r v ∧ paid v.state=paid u.state+cash xs := by
  induction xs generalizing u with
  | nil => simp [play] at g;subst v;exact ⟨e,by simp [cash]⟩
  | cons x xs ih =>
    simp only [play,Option.bind] at g
    cases h : stage b (p x.time) u x with
    | none => rw [h,missing] at g;contradiction
    | some a =>
      rw [h] at g
      obtain ⟨l,m⟩ := carries _ _ _ _ _ _ e h
      obtain ⟨f,w⟩ := ih _ l g
      exact ⟨f,by rw [w,m,cash,Nat.add_assoc]⟩

theorem allVariants (r b t xs u) (m : some u∈alternatives r b t xs) :
    Holder.Agrees u.state ∧ recognized u.log+u.state.current.b.units=r.b.units ∧
      recognized u.log+u.state.ineffective=cash (atDate t xs) := by
  obtain ⟨_,p,_,g⟩ := (reachable ..).mp m
  obtain ⟨⟨a,y,h⟩,l⟩ := along r b p ⟨beginAt r,[]⟩ _ _ ⟨rfl,by simp [assigned,beginAt],rfl⟩ g
  simp only [assigned,paid,beginAt] at y l
  exact ⟨a,by omega,by omega⟩

end Dogma.Cession.Mail.Outcomes
