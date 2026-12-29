import Dogma.LossPrice
set_option autoImplicit false
namespace Dogma.Injury.Price
abbrev Quote := Obligations.Damages.Quote Nat
structure Need where
  product : Key
  currency : Key
  quantity : Nat
  deriving DecidableEq, Repr
def matchesAt (b : Basis) (m : Need) (s : Moment) (q : Quote) :=
  q.item==m.product && q.place==b.place && q.currency==m.currency && q.day==b.date &&
    (Moment.mk q.known.day q.known.withinDay).through s && decide (b.date≤s.day)
def rates (b m s) (qs : List Quote) :=
  (qs.filter (matchesAt b m s)).map (fun q => q.unitPrice)

theorem quote_iff (b m s qs n) : n ∈ rates b m s qs ↔
    ∃ q ∈ qs, q.item=m.product ∧ q.place=b.place ∧ q.currency=m.currency ∧
    q.day=b.date ∧ (Moment.mk q.known.day q.known.withinDay).through s=true ∧ b.date≤s.day ∧ q.unitPrice=n := by
  simp [rates,List.mem_map,List.mem_filter,matchesAt,and_assoc]
inductive Result where
  | priced (atPrice value : Nat)
  | noQuote | inconsistent
  deriving DecidableEq, Repr
def compute (k : Nat) : List Nat → Result
  | [] => .noQuote
  | x::xs => if xs.all (·==x) then .priced x (k*x) else .inconsistent

theorem definite (k xs p n) : compute k xs=.priced p n ↔
    p ∈ xs ∧ (∀ w ∈ xs, w=p) ∧ k*p=n := by
  cases xs with
  | nil => simp [compute]
  | cons x xs =>
    rw [List.forall_mem_cons]
    cases h : xs.all (·==x) <;> simp only [compute,h,if_true,Bool.false_eq_true,if_false,
      List.mem_cons]
    · constructor
      · intro eq; cases eq
      rintro ⟨_,⟨rfl,hx⟩,_⟩
      have tr : xs.all (·==x)=true := by simpa [List.all_eq_true] using hx
      rw [h] at tr; cases tr
    simp [List.all_eq_true] at h
    simp only [Result.priced.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨.inl rfl,⟨rfl,h⟩,rfl⟩
    rintro ⟨_,⟨rfl,_⟩,e⟩; exact ⟨rfl,e⟩

def arising (c : Case) (s : Moment) :=
  c.venue.born.through s && [c.performance,c.receipt,c.suit,c.concluded].all
    (fun x => (visible s x).all c.venue.born.through)

theorem arising_iff (c s) : arising c s=true ↔
    c.venue.born.through s=true ∧
    ∀ x ∈ [c.performance,c.receipt,c.suit,c.concluded], ∀ d, x=some d → d.through s=true →
      c.venue.born.through d=true := by
  have h (x : Option Moment) : (visible s x).all c.venue.born.through=true ↔
      ∀ d, x=some d → d.through s=true → c.venue.born.through d=true := by
    cases x with
    | none => simp [visible,Option.filter]
    | some d => cases hd : d.through s <;> simp [visible,Option.filter,hd]
  simp only [arising,Bool.and_eq_true,List.all_eq_true,h]

def stage (c : Case) (s : Moment) :=
  arising c s &&
  (c.special.all fun b => b.origin==.law || b.origin==.act || b.origin==.clause) &&
    (visible s c.concluded).all (fun j => c.suit.any fun f => f.through j)
def assess (v a r c s) (m : Need) (qs : List Quote) :=
  if stage c s && decide (0<m.quantity) then
    (bases v a r c s).map fun b => (b,compute m.quantity (rates b m s qs))
  else []
theorem priced (v a r c s m qs b p n) : (b,Result.priced p n) ∈ assess v a r c s m qs ↔
    stage c s=true ∧ 0<m.quantity ∧ (b ∈ earlier v a c s ∨ b ∈ judicial r c s) ∧
    p ∈ rates b m s qs ∧ (∀ w ∈ rates b m s qs, w=p) ∧ m.quantity*p=n := by
  simp only [assess,on,List.mem_map,bases,Joint.append,and_assoc,definite,
    Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨g,q,x,h,rfl,t⟩; exact ⟨g,q,h,t⟩
  rintro ⟨g,q,h,t⟩; exact ⟨g,q,_,h,rfl,t⟩

def portions (a r) (c : Case) (s : Moment) (m : Need) (qs : List Quote) (paid : Nat) :=
  if 0<paid ∧ paid<m.quantity ∧ (visible s c.receipt).isSome=true
  then (assess .quotation a r {c with grounds:=false} s {m with quantity:=paid} qs).bind fun x =>
    ((assess .quotation a r {c with receipt:=none} s {m with quantity:=m.quantity-paid} qs).filter
      fun y => x.1.place==y.1.place).map fun y => (x,y)
  else []

theorem split_at (a r c s m qs paid x y) : (x,y) ∈ portions a r c s m qs paid ↔
    0<paid ∧ paid<m.quantity ∧ (visible s c.receipt).isSome=true ∧
    x ∈ assess .quotation a r {c with grounds:=false} s {m with quantity:=paid} qs ∧
    y ∈ assess .quotation a r {c with receipt:=none} s {m with quantity:=m.quantity-paid} qs ∧
    x.1.place=y.1.place := by
  simp [portions,on,Joint.collect,List.mem_map,List.mem_filter,and_assoc]
  intro _ _ _
  constructor
  · rintro ⟨_,i,_,j,k,rfl,rfl⟩; exact ⟨i,j,k⟩
  rintro ⟨i,j,k⟩; exact ⟨_,i,_,j,k,rfl,rfl⟩

theorem oneVenue (a r c s m qs paid x y) (pair : (x,y) ∈ portions a r c s m qs paid) :
    x.1.place=y.1.place ∧ c.venue.born.through s=true ∧
      ∀ d, c.receipt=some d → d.through s=true → c.venue.born.through d=true := by
  obtain ⟨_,_,_,q,_,same⟩ := (split_at ..).mp pair
  have good : stage {c with grounds:=false} s=true := by
    unfold assess at q
    split at q
    · rename_i ok; exact ((Bool.and_eq_true ..).mp ok).1
    · cases q
  simp only [stage,Bool.and_eq_true] at good
  have z := (arising_iff ..).mp good.1.1
  exact ⟨same,z.1,z.2 _ (List.Mem.tail _ (List.Mem.head _))⟩



inductive PlaceChoice where | common | specialThenCourt
  deriving Repr, DecidableEq

def together (v : PlaceChoice) (r : Reach) (c : Case) (x y : Basis) :=
  x.place==y.place ||
    (v==.specialThenCourt && r==.sentence && c.special==some x && y.origin==.adjudged)

def byPortion (v : PlaceChoice) (a r) (c : Case) (s : Moment) (m : Need)
    (qs : List Quote) (paid : Nat) :=
  if 0<paid ∧ paid<m.quantity ∧ (visible s c.receipt).isSome=true
  then (assess .quotation a r {c with grounds:=false} s {m with quantity:=paid} qs).bind fun x =>
    ((assess .quotation a r {c with receipt:=none} s {m with quantity:=m.quantity-paid} qs).filter
      fun y => together v r c x.1 y.1).map fun y => (x,y)
  else []

theorem together_iff (v a r c s m qs paid x y) :
    (x,y) ∈ byPortion v a r c s m qs paid ↔
    0<paid ∧ paid<m.quantity ∧ (visible s c.receipt).isSome=true ∧
    x ∈ assess .quotation a r {c with grounds:=false} s {m with quantity:=paid} qs ∧
    y ∈ assess .quotation a r {c with receipt:=none} s {m with quantity:=m.quantity-paid} qs ∧
    (x.1.place=y.1.place ∨
     v=.specialThenCourt ∧ r=.sentence ∧ c.special=some x.1 ∧ y.1.origin=.adjudged) := by
  simp [byPortion,on,Joint.collect,List.mem_map,List.mem_filter,together,and_assoc]
  intro _ _ _
  constructor
  · rintro ⟨_,i,_,j,k,rfl,rfl⟩; exact ⟨i,j,k⟩
  rintro ⟨i,j,k⟩; exact ⟨_,i,_,j,k,rfl,rfl⟩

theorem unchanged (a r c s m qs paid x y) :
    (x,y) ∈ byPortion .common a r c s m qs paid ↔ (x,y) ∈ portions a r c s m qs paid := by
  simp [together_iff,split_at]

theorem crossPrice (v a r c s m qs paid x y)
    (h : (x,y) ∈ byPortion v a r c s m qs paid) (diff : x.1.place≠y.1.place) :
    v=.specialThenCourt ∧ r=.sentence ∧ c.special=some x.1 ∧ y.1.origin=.adjudged ∧
    (x,y) ∉ portions a r c s m qs paid := by
  obtain ⟨_,_,_,_,_,q⟩ := (together_iff ..).mp h
  obtain ⟨i,j,k,l⟩ := q.resolve_left diff
  exact ⟨i,j,k,l,fun w => diff (oneVenue _ _ _ _ _ _ _ _ _ w).1⟩

end Dogma.Injury.Price
