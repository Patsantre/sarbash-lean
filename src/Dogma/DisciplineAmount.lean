import Dogma.DisciplineCompare



set_option autoImplicit false
namespace Dogma.Overdue.Period.Discipline
open Interest (Schedule One InterestDue)
open PolicyTest (credit)
def Below (r s : Schedule) :=
  ∀ d x y, r d=some x → s d=some y → x≤y

theorem rateStep (b s f k j d a z)
    (x : credit b s f k d=some a) (y : credit b s f j d=some z) :
    a+j=z+k := by
  obtain ⟨_,⟨q,m,h,c,p,e,r,t,u,v,w⟩,_⟩ := (PolicyTest.needed ..).mp x
  have member : q.rate+j ∈ curve b f.rates.forum (.byCredit j) d s.day f.rates.table := by
    refine List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨m,?_⟩,rfl⟩
    simp [appliesRate,rightMarket,h,c,p,e,r,t,u,v]
  have := ((PolicyTest.needed ..).mp y).2.2 _ member
  omega

theorem scaled (r s y w) (h : Below r s) : Below (scale y w r) (scale y w s) := by
  intro d x z a b
  unfold scale at a b
  split at a
  · next ok =>
    rw [if_pos ok] at b
    obtain ⟨u,i,rfl⟩ := Option.map_eq_some.mp a
    obtain ⟨v,j,rfl⟩ := Option.map_eq_some.mp b
    exact Nat.mul_le_mul_right _ (h _ _ _ i j)
  contradiction

theorem day (p r s d a z) (h : Below r s) (x : One p r d a) (y : One p s d z) : a≤z := by
  rcases x with ⟨_,rfl⟩|⟨n,k,u,v,rk,rfl⟩
  · exact Nat.zero_le _
  rcases y with ⟨q,_⟩|⟨m,j,q,_,sj,rfl⟩
  · rw [q] at u
    cases u
    omega
  have nm := Option.some.inj (u.symm.trans q)
  rw [nm]
  exact Nat.mul_le_mul_left _ (h _ _ _ rk sj)

theorem sum (p r s d n a z) (h : Below r s) (x : InterestDue p r d n a)
    (y : InterestDue p s d n z) : a≤z := by
  induction x generalizing z with
  | empty => exact Nat.zero_le _
  | next one _ ih =>
    cases y with
    | next two tail => exact Nat.add_le_add (day _ _ _ _ _ _ h one two) (ih _ tail)

theorem monotone (v c u i y w k j x z)
    (a : borrowing v c u i y w k=some x)
    (b : borrowing v c u i y w j=some z) (kj : k≤j) : x≤z := by
  obtain ⟨_,_,_,r,old,_,lo,_⟩ := (borrowing_iff ..).mp a
  obtain ⟨_,_,_,s,new,_,_,hi⟩ := (borrowing_iff ..).mp b
  have h : Below (credit c.book.reason.debt c.asOf i.papers k)
      (credit c.book.reason.debt c.asOf i.papers j) := by
    intro d t e a1 b1
    have := rateStep _ _ _ _ _ _ _ _ a1 b1
    omega
  have cmp := sum _ _ _ _ _ _ _ (scaled _ _ y w h) old new
  by_cases ok : x≤z
  · exact ok
  have q : (z+1)*(10000*y) ≤ x*(10000*y) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem roundedTie (v c u i y w k j x z)
    (a : borrowing v c u i y w k=some x)
    (b : borrowing v c u i y w j=some z) (kj : k≤j) (n)
    (total : InterestDue (principal v c u)
      (scale y w (credit c.book.reason.debt c.asOf i.papers j))
      c.start.day (count c) n) :
    x=z ↔ n+10000*y/2 < (x+1)*(10000*y) := by
  have h := monotone _ _ _ _ _ _ _ _ _ _ a b kj
  obtain ⟨_,_,_,m,q,_,lo,hi⟩ := (borrowing_iff ..).mp b
  have eq := Option.some.inj (((Interest.accrue_iff ..).mpr q).symm.trans
    ((Interest.accrue_iff ..).mpr total))
  subst m
  constructor
  · rintro rfl
    exact hi
  intro lt
  by_cases e : x=z
  · exact e
  have k1 : (x+1)*(10000*y) ≤ z*(10000*y) := Nat.mul_le_mul_right _ (by omega)
  omega
end Dogma.Overdue.Period.Discipline
