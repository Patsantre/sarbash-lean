import Dogma.PartialPrice
set_option autoImplicit false
namespace Dogma.Injury.Price.Partial

theorem chosen (v a r c s m qs x) (h : x ∈ assess v a r c s m qs) :
    x.1 ∈ earlier v a c s ∨ x.1 ∈ judicial r c s := by
  unfold assess at h
  split at h
  · obtain ⟨b,k,rfl⟩ := List.mem_map.mp h
    exact (Joint.append ..).mp k
  · cases h

def start (f : File) := {sheet f with grounds:=false}
def finish (f : File) := {sheet f with receipt:=none}

theorem paid (f b) (h : ready f=true) :
    b ∈ earlier .quotation .payment (start f) f.seen ↔
    ∃ place, Venue.Legal .quote .all false f.town place ∧
      Basis.mk .redress place f.receipt.time.day=b := by
  obtain ⟨_,_,_,_,e,u,_⟩ := (linked ..).mp h
  have z : f.receipt.time.through f.seen=true := by
    simp only [Moment.before_iff,Moment.through_iff] at e u ⊢;omega
  rw [ordinary _ _ _ _ _ (show (start f).special=none from rfl)]
  simp [standard,visible,useDay,start,sheet,z,Option.filter,Option.any,and_assoc]

theorem lawsuit (f b) (h : ready f=true) :
    b ∈ earlier .quotation .payment (finish f) f.seen ↔
    ∃ place, Venue.Legal .quote .all false f.town place ∧
      Basis.mk .filed place f.filed.day=b := by
  obtain ⟨_,_,_,_,_,u,_⟩ := (linked ..).mp h
  rw [ordinary _ _ _ _ _ (show (finish f).special=none from rfl)]
  simp [standard,visible,useDay,finish,sheet,u,Option.filter,Option.any,and_assoc]

theorem dates (f n x y) (h : (n,x,y) ∈ options f) :
    Venue.Legal .quote .all false f.town x.1.place ∧ x.1.place=y.1.place ∧
    x.1.origin=.redress ∧ x.1.date=f.receipt.time.day ∧
    ((y.1.origin=.filed ∧ y.1.date=f.filed.day) ∨
     (y.1.origin=.adjudged ∧ ∃ t, f.decision=some t ∧ f.filed.through t=true ∧
       t.through f.seen=true ∧ f.grounds=true ∧ y.1.date=t.day)) := by
  obtain ⟨g,p,_⟩ := (collected ..).mp h
  obtain ⟨_,_,_,q,w,l⟩ := (split_at ..).mp p
  have ob : x.1 ∈ earlier .quotation .payment (start f) f.seen := by
    rcases chosen _ _ _ _ _ _ _ _ q with d|j
    · exact d
    · obtain ⟨_,_,_,_,_,_,e,_⟩ := (judgment ..).mp j
      contradiction
  obtain ⟨a,k,eq⟩ := (paid _ _ g).mp ob
  rw [←eq] at l ⊢
  refine ⟨k,l,rfl,rfl,?_⟩
  rcases chosen _ _ _ _ _ _ _ _ w with d|j
  · obtain ⟨_,_,e⟩ := (lawsuit _ _ g).mp d
    left;rw [←e];exact ⟨rfl,rfl⟩
  · obtain ⟨i,t,law,m,y,z,b,_,_,_,e⟩ := (judgment ..).mp j
    have law1 : f.filed=i := Option.some.inj law
    subst i
    right;rw [←e];exact ⟨rfl,t,m,y,z,b,rfl⟩
theorem uniqueUnits (f n m x y z w) (h : (n,x,y) ∈ options f)
    (k : (m,z,w) ∈ options f) (p : x.1.place=z.1.place) : n=m := by
  obtain ⟨_,_,e,d,_⟩ := dates _ _ _ _ h
  obtain ⟨_,_,a,b,_⟩ := dates _ _ _ _ k
  obtain ⟨_,_,_,r,hr,pr,c,_⟩ := sum _ _ _ _ h
  obtain ⟨_,_,_,t,ht,_,l,_⟩ := sum _ _ _ _ k
  have u := ((split_at ..).mp ((collected ..).mp h).2.1).2.2.2.1
  have v := ((split_at ..).mp ((collected ..).mp k).2.1).2.2.2.1
  rcases x with ⟨⟨j,i,g⟩,s⟩
  rcases z with ⟨⟨j',i',g'⟩,s'⟩
  simp only at e d a b p hr ht
  subst j j' i g g' s s'
  obtain ⟨_,_,_,_,eq,_⟩ := (priced ..).mp u
  obtain ⟨_,_,_,mem,_⟩ := (priced ..).mp v
  have same : t=r := eq _ mem
  rw [same] at l
  exact Nat.eq_of_mul_eq_mul_right pr (c.trans l.symm)
end Dogma.Injury.Price.Partial
