import Dogma.MarketObject




set_option autoImplicit false
namespace Dogma.Injury.Replace.MarketObject

def screen (f : File) (k : Nat) (q : Spot) (kind : Bool) :=
  q.place == k && q.against == target f.original && kind &&
  q.currency == f.original.currency && q.comparable && q.atTime == f.original.stopped &&
  q.atTime.through q.known && q.known.through f.seen

theorem originalSpot (f : File) (k : Nat) (q : Spot) :
    Replace.filter f.original f.seen k q =
      screen f k q (alike f.original.duty.object q.product) := rfl

def admissible (f : File) (k : Nat) (q : Spot) :=
  screen f k q (isRight q.product) && confirmed f q.product (listing q)

def Listed (f : File) (k : Nat) (q : Spot) : Prop :=
  q ∈ f.quotes ∧ q.place = k ∧ q.against = target f.original ∧
  (∃ j, q.product = .right j) ∧ q.currency = f.original.currency ∧
  q.comparable = true ∧ q.atTime = f.original.stopped ∧
  q.atTime.through q.known = true ∧ q.known.through f.seen = true ∧
  Assessed f q.product (.market k f.original.stopped)

def offers (f : File) (k : Nat) := f.quotes.filter (admissible f k)
def values (f : File) (k : Nat) := (offers f k).map Spot.price

theorem offers_iff (f k q) : q ∈ offers f k ↔ Listed f k q := by
  simp only [offers, List.mem_filter, admissible, screen, Bool.and_eq_true, beq_iff_eq,
    right_iff, confirmed_iff, listing, Listed, and_assoc]
  by_cases hp : q.place = k
  · by_cases ht : q.atTime = f.original.stopped <;> simp [hp,ht]
  · simp [hp]

def Uniform (f : File) (k p : Nat) : Prop :=
  (∃ q, Listed f k q ∧ q.price = p) ∧ ∀ q, Listed f k q → q.price = p

theorem uniform_iff (f k p) : unique (values f k) = some p ↔ Uniform f k p := by
  rw [price_iff]
  simp only [values, List.mem_map, offers_iff, Uniform]
  exact and_congr_right fun _ => ⟨fun h q m => h _ ⟨q,m,rfl⟩, by
    rintro h _ ⟨q,m,rfl⟩
    exact h q m⟩

theorem empty_iff (f k) : values f k = [] ↔ ¬ ∃ q, Listed f k q := by
  simp only [← offers_iff, values]
  cases offers f k with
  | nil => simp
  | cons q qs =>
    have h : ∃ x, x ∈ q :: qs := ⟨q, by simp⟩
    simp only [h]
    simp



def forOffer (f : File) (t : Transit) :=
  (offers f t.fromPlace).any (fun q => t.objects == pair f.original q.product)

def remote (f : File) (k : Nat) : Option Index :=
  f.route.bind fun t => t.read.bind fun a =>
    if suitable k f.original f.seen a && forOffer f t then
      (unique (values f t.fromPlace)).map (fun p => ⟨t.fromPlace,p,a.freight + a.other,k⟩)
    else none

def Foreign (f : File) (k : Nat) (i : Index) : Prop :=
  ∃ t x y p, f.route = some t ∧ t.freight = some x ∧ t.other = some y ∧
    t.fromPlace ≠ k ∧ t.destination = k ∧ t.absent = .yes ∧ t.reasonable = .yes ∧
    f.original.stopped.through t.known = true ∧ t.known.through f.seen = true ∧
    (∃ q, Listed f t.fromPlace q ∧ t.objects = pair f.original q.product) ∧
    Uniform f t.fromPlace p ∧ i = ⟨t.fromPlace,p,x+y,k⟩

theorem remote_iff (f k i) : remote f k = some i ↔ Foreign f k i := by
  have onMarket (t : Transit) : forOffer f t = true ↔
      ∃ q, Listed f t.fromPlace q ∧ t.objects = pair f.original q.product := by
    simp only [forOffer, List.any_eq_true, offers_iff, beq_iff_eq]
  simp only [remote, Option.bind_eq_some, transit_iff, Defects.if_result,
    Bool.and_eq_true, onMarket, Option.map_eq_some', uniform_iff]
  constructor
  · rintro ⟨t,e,_,⟨x,y,h,j,rfl⟩,⟨good,b⟩,p,w,rfl⟩
    simp [suitable, Transit.terms, and_assoc] at good
    obtain ⟨n,d,_,_,_,a,r,l,u⟩ := good
    exact ⟨t,x,y,p,e,h,j,n,d,a,r,l,u,b,w,rfl⟩
  · rintro ⟨t,x,y,p,e,h,j,n,d,a,r,l,u,b,w,rfl⟩
    refine ⟨t,e,t.terms x y,⟨x,y,h,j,rfl⟩,⟨?_,b⟩,p,w,rfl⟩
    obtain ⟨q,_,eq⟩ := b
    simp [suitable, Transit.terms, eq, pair, n, d, a, r, l, u]

def atPlace (f : File) (k : Nat) : Option Index :=
  if values f k = [] then remote f k
  else (unique (values f k)).map fun p => ⟨k,p,0,k⟩

def PriceAt (f : File) (k : Nat) (i : Index) : Prop :=
  (∃ p, Uniform f k p ∧ i = ⟨k,p,0,k⟩) ∨
  ((¬ ∃ q, Listed f k q) ∧ Foreign f k i)

theorem atPlace_iff (f k i) : atPlace f k = some i ↔ PriceAt f k i := by
  by_cases e : values f k = []
  · have empty := (empty_iff ..).mp e
    have absent (p) : ¬ Uniform f k p := by
      rintro ⟨⟨q,h,_⟩,_⟩
      exact empty ⟨q,h⟩
    simp [atPlace, e, remote_iff, PriceAt, absent, empty]
  · have present := mt (empty_iff f k).mpr e
    simp only [atPlace, if_neg e, Option.map_eq_some', uniform_iff, PriceAt,
      present, false_and, or_false]
    exact exists_congr fun p => and_congr_right fun _ => eq_comm

def indices (f : File) := (Venue.place f.original.venue).filterMap (atPlace f)

def Current (f : File) (i : Index) : Prop :=
  ∃ k, Venue.Legal .quote .all false f.original.venue k ∧ PriceAt f k i

theorem indices_iff (f i) : i ∈ indices f ↔ Current f i := by
  simp only [indices, Forfeit.mapped, Venue.place, Venue.answers_iff, atPlace_iff, Current]

theorem priority (f k i q) (valid : atPlace f k = some i) (h : Listed f k q) :
    i = ⟨k,q.price,0,k⟩ := by
  rcases (atPlace_iff ..).mp valid with ⟨p,w,rfl⟩ | ⟨empty,_⟩
  · rw [w.2 q h]
  · exact False.elim (empty ⟨q,h⟩)

theorem needsBoth (f k i) (h : atPlace f k = some i) (away : i.place ≠ k) :
    ∃ t x y, f.route = some t ∧ t.freight = some x ∧ t.other = some y ∧
      i.costs = x + y ∧ t.absent = .yes ∧ t.reasonable = .yes := by
  rcases (atPlace_iff ..).mp h with ⟨_,_,rfl⟩ | ⟨_,t,x,y,_,e,a,b,_,_,l,r,_,_,_,_,rfl⟩
  · exact False.elim (away rfl)
  · exact ⟨t,x,y,e,a,b,rfl,l,r⟩



theorem missingCharge_iff (f : File) (k : Nat) (i : Index) (t : Transit)
    (route : f.route = some t) (missing : t.freight = none ∨ t.other = none) :
    atPlace f k = some i ↔ ∃ p, Uniform f k p ∧ i = ⟨k,p,0,k⟩ := by
  rw [atPlace_iff, PriceAt]
  have impossible : ¬ Foreign f k i := by
    rintro ⟨u,x,y,_,e,a,b,_⟩
    obtain rfl := Option.some.inj (route.symm.trans e)
    rcases missing with h | h
    · rw [h] at a
      cases a
    · rw [h] at b
      cases b
  simp only [impossible, and_false, or_false]

end Dogma.Injury.Replace.MarketObject
