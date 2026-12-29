import Dogma.ReplaceDeal
set_option autoImplicit false
namespace Dogma.Injury.Replace
structure Spot where
  place : Nat
  against : Target
  product : Object
  currency : Key
  atTime : Moment
  known : Moment
  comparable : Bool
  price : Nat
  deriving DecidableEq, Repr
structure Elsewhere where
  fromPlace : Nat
  absent : Evidence
  reasonable : Evidence
  known : Moment
  freight : Nat
  other : Nat
  destination : Nat
  against : Target
  currency : Key
  onDate : Moment
  deriving DecidableEq, Repr
structure Index where
  place : Nat
  price : Nat
  costs : Nat
  atPlace : Nat
  deriving DecidableEq, Repr
def filter (c : Contract) (s : Moment) (k : Nat) (q : Spot) :=
  q.place==k && q.against==target c && alike c.duty.object q.product && q.currency==c.currency && q.comparable &&
    q.atTime==c.stopped && q.atTime.through q.known && q.known.through s

def prices (c s k) (qs : List Spot) := (qs.filter (filter c s k)).map Spot.price
theorem rates (c s k qs p) : p ∈ prices c s k qs ↔
    ∃ q ∈ qs, q.place=k ∧ q.against=target c ∧ alike c.duty.object q.product=true ∧
      q.currency=c.currency ∧
      q.comparable=true ∧ q.atTime=c.stopped ∧ q.atTime.through q.known=true ∧
      q.known.through s=true ∧ q.price=p := by
  simp [prices,filter,List.mem_map,List.mem_filter,and_assoc]

def unique (xs : List Nat) :=
  match Price.compute 1 xs with
  | .priced p _ => some p
  | _ => none
theorem price_iff (xs p) : unique xs=some p ↔ p ∈ xs ∧ ∀ n ∈ xs, n=p := by
  constructor
  · unfold unique
    cases h : Price.compute 1 xs <;> simp
    intro e
    subst p
    exact ⟨((Price.definite ..).mp h).1,((Price.definite ..).mp h).2.1⟩
  rintro ⟨a,b⟩
  rw [unique,(Price.definite 1 xs p (1*p)).mpr ⟨a,b,rfl⟩]

def suitable (k : Nat) (c : Contract) (s : Moment) (a : Elsewhere) :=
  a.fromPlace != k && a.destination==k && a.against==target c && a.currency==c.currency &&
    a.onDate==c.stopped && a.absent==.yes && a.reasonable==.yes &&
    c.stopped.through a.known && a.known.through s
def move (k : Nat) (c : Contract) (s : Moment) (qs : List Spot) (a : Elsewhere) : Option Index :=
  if suitable k c s a then
    (unique (prices c s a.fromPlace qs)).map fun p => ⟨a.fromPlace,p,a.freight+a.other,k⟩
  else none
def spot (k : Nat) (c : Contract) (s : Moment) (qs : List Spot) (other : Option Elsewhere) : Option Index :=
  if prices c s k qs=[] then other.bind (move k c s qs)
  else (unique (prices c s k qs)).map fun p => ⟨k,p,0,k⟩

theorem localPrice (k c s qs a) (h : prices c s k qs≠[]) (b) : spot k c s qs a=some b ↔
    ∃ p, (p ∈ prices c s k qs ∧ ∀ n ∈ prices c s k qs, n=p) ∧ Index.mk k p 0 k=b := by
  simp only [spot,if_neg h,Option.map_eq_some',price_iff]

theorem priority (k c s qs other i) (h : spot k c s qs other=some i)
    (q : Spot) (inList : q ∈ qs) (matchAt : filter c s k q=true) :
    i=⟨k,q.price,0,k⟩ := by
  have here : q.price ∈ prices c s k qs :=
    List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨inList,matchAt⟩,rfl⟩
  have nonempty : prices c s k qs ≠ [] := by intro e; rw [e] at here; cases here
  obtain ⟨p,⟨_,eq⟩,rfl⟩ := (localPrice _ _ _ _ _ nonempty _).mp h
  rw [eq _ here]

theorem fallback (k c s qs a) (h : prices c s k qs=[]) (b) : spot k c s qs a=some b ↔
    ∃ d, a=some d ∧ d.fromPlace≠k ∧ d.destination=k ∧ d.against=target c ∧
      d.currency=c.currency ∧ d.onDate=c.stopped ∧ d.absent=.yes ∧ d.reasonable=.yes ∧
      c.stopped.through d.known=true ∧ d.known.through s=true ∧
      ∃ p, (p ∈ prices c s d.fromPlace qs ∧ ∀ n ∈ prices c s d.fromPlace qs, n=p) ∧
        Index.mk d.fromPlace p (d.freight+d.other) k=b := by
  simp only [spot,if_pos h,Option.bind_eq_some,move,Defects.if_result,Option.map_eq_some',price_iff]
  simp [suitable,and_assoc]

def current (c : Contract) (s : Moment) (qs : List Spot) (a : Option Elsewhere) :=
  (Venue.place c.venue).filterMap fun p => spot p c s qs a

theorem current_iff (c s qs a b) : b ∈ current c s qs a ↔
    ∃ p, Venue.Legal .quote .all false c.venue p ∧ spot p c s qs a=some b := by
  simp [current,Forfeit.mapped,Venue.place,Venue.answers_iff]
theorem spotOrigin (k c s qs a i) (h : spot k c s qs a=some i) :
    i.atPlace=k ∧
      (i.place=k ∧ i.costs=0 ∨ ∃ d, a=some d ∧ d.destination=k ∧
        d.against=target c ∧ d.currency=c.currency ∧ d.onDate=c.stopped ∧
        prices c s k qs=[] ∧ i.place=d.fromPlace ∧ i.costs=d.freight+d.other) := by
  by_cases empty : prices c s k qs=[]
  · obtain ⟨d,doc,_,dest,bind,curr,stamp,_,_,_,_,_,_,rfl⟩ := (fallback _ _ _ _ _ empty _).mp h
    exact ⟨rfl,.inr ⟨d,doc,dest,bind,curr,stamp,empty,rfl,rfl⟩⟩
  · obtain ⟨_,_,rfl⟩ := (localPrice _ _ _ _ _ empty _).mp h
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩

theorem currentOrigin (c s qs a i) (h : i ∈ current c s qs a) :
    Venue.Legal .quote .all false c.venue i.atPlace ∧
    spot i.atPlace c s qs a=some i := by
  obtain ⟨p,g,k⟩ := (current_iff ..).mp h
  rw [(spotOrigin _ _ _ _ _ _ k).1]
  exact ⟨g,k⟩


def bySite (c : Contract) (s : Moment) (qs : List Spot) (a : Option Elsewhere) :=
  (Venue.place c.venue).map fun p => (p,spot p c s qs a)

theorem bySite_iff (c s qs a p x) : (p,x) ∈ bySite c s qs a ↔
    Venue.Legal .quote .all false c.venue p ∧ spot p c s qs a=x := by
  simp [bySite,Venue.place,Venue.answers_iff]
  constructor
  · rintro ⟨_,g,rfl,k⟩; exact ⟨g,k⟩
  rintro ⟨g,k⟩; exact ⟨_,g,rfl,k⟩

end Dogma.Injury.Replace
