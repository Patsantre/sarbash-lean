import Dogma.AgencyPositions


set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace Dogma.Agency.Ledger

def pathAt (t : Moment) (x : Leg) :=
  {x with later:=x.later.filter fun p => p.time.through t}

def known (xs : List Leg) (t : Moment) :=
  (xs.filter (fun x => x.first.time.through t)).map (pathAt t)



def anchored (xs : List Leg) (t : Moment) :=
  xs.all fun x => x.first.time.through t || !(x.later.any fun p => p.time.through t)

def Anchored (xs : List Leg) (t : Moment) :=
  ∀ x∈xs, ∀ p∈x.later, p.time.through t=true → x.first.time.through t=true

theorem anchored_iff (xs t) : anchored xs t=true ↔ Anchored xs t := by
  simp only [anchored,Anchored,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true]
  constructor
  · intro h x i p q d
    rcases h x i with yes|no
    · exact yes
    have k : x.later.any (fun e => e.time.through t)=true := List.any_eq_true.mpr ⟨p,q,d⟩
    simp [k] at no
  intro h x i
  cases u : x.later.any (fun p => p.time.through t) with
  | false => exact Or.inr rfl
  | true =>
    obtain ⟨p,q,d⟩ := List.any_eq_true.mp u
    exact Or.inl (h x i p q d)

theorem throughDate (xs t e) (u : e∈rows (known xs t)) :
    e∈rows xs ∧ e.time.through t=true := by
  obtain ⟨x,m,v⟩ := (physical ..).mp u
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,g⟩ := List.mem_filter.mp k
  rcases v with rfl|h
  · exact ⟨(physical ..).mpr ⟨q,j,Or.inl rfl⟩,g⟩
  obtain ⟨y,z⟩ := List.mem_filter.mp h
  exact ⟨(physical ..).mpr ⟨q,j,Or.inr y⟩,z⟩

theorem available (xs t e) (u : Anchored xs t) :
    e∈rows (known xs t) ↔ e∈rows xs ∧ e.time.through t=true := by
  refine ⟨throughDate _ _ _,?_⟩
  rintro ⟨h,a⟩
  obtain ⟨x,m,i⟩ := (physical ..).mp h
  apply (physical ..).mpr
  rcases i with rfl|k
  · exact ⟨_,List.mem_map_of_mem _ (List.mem_filter.mpr ⟨m,a⟩),Or.inl rfl⟩
  exact ⟨_,List.mem_map_of_mem _ (List.mem_filter.mpr ⟨m,u x m e k a⟩),
    Or.inr (List.mem_filter.mpr ⟨k,a⟩)⟩

end Dogma.Agency.Ledger
