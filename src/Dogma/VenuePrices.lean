import Dogma.PriceQuotes



set_option autoImplicit false
namespace Dogma.Injury.Price.Market
def places (u : Venue.Voice) (c : Case) := Venue.answers u .all false c.venue
def initial (u : Venue.Voice) (v : Reading) (a : AfterSuit) (c : Case) (s : Moment) : List Basis :=
  match c.special with
  | some _ => earlier v a c s
  | none =>
    match standard v a c s with
    | none => []
    | some (k,d) => (places u c).map (fun p => ⟨k,p,d⟩)
def court (u : Venue.Voice) (r : Reach) (c : Case) (s : Moment) : List Basis :=
  match c.suit,c.concluded with
  | some f,some j =>
    if f.through j && j.through s && c.grounds && (c.special.isNone || r==.sentence)
    then (places u c).map fun p => ⟨.adjudged,p,j.day⟩
    else []
  | _,_ => []
def atMarket (u v a r c s) (m : Need) (qs : List Quote) :=
  if stage c s && decide (0<m.quantity) then
    (initial u v a c s ++ court u r c s).map fun b => (b,compute m.quantity (rates b m s qs))
  else []

theorem oldFirst (v a c s) : initial .quote v a c s=earlier v a c s := by
  cases h : c.special <;> simp only [initial,earlier,h] <;> rfl
theorem oldCourt (r c s) : court .quote r c s=judicial r c s := rfl
theorem reproduce (v a r c s m qs) :
    atMarket .quote v a r c s m qs=assess v a r c s m qs := by
  simp only [atMarket,oldFirst,oldCourt,assess,bases]

theorem main (u v a c s b) (p : c.special=none) : b ∈ initial u v a c s ↔
    ∃ k d, standard v a c s=some (k,d) ∧
      ∃ place, Venue.Legal u .all false c.venue place ∧ Basis.mk k place d=b := by
  simp [initial,p]
  cases standard v a c s with
  | none => simp
  | some kd =>
    rcases kd with ⟨k,d⟩
    simp [List.mem_map,places,Venue.answers_iff]
    constructor
    · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩
    rintro ⟨a,y,⟨rfl,rfl⟩,h⟩; exact h
theorem judge (u r c s b) : b ∈ court u r c s ↔
    ∃ f j, c.suit=some f ∧ c.concluded=some j ∧ f.through j=true ∧ j.through s=true ∧
    c.grounds=true ∧ (c.special=none ∨ r=.sentence) ∧
    ∃ p, Venue.Legal u .all false c.venue p ∧ Basis.mk .adjudged p j.day=b := by
  have hn : c.special.isNone=true ↔ c.special=none := by cases c.special <;> simp
  cases x : c.suit <;> cases y : c.concluded <;>
    simp [court,x,y,on,hn,List.mem_map,places,Venue.answers_iff,and_assoc]
theorem listed (u v a r c s m qs b z) : (b,z) ∈ atMarket u v a r c s m qs ↔
    stage c s=true ∧ 0<m.quantity ∧ (b ∈ initial u v a c s ∨ b ∈ court u r c s) ∧
    compute m.quantity (rates b m s qs)=z := by
  simp only [atMarket,on,List.mem_map,Joint.append,and_assoc,Prod.mk.injEq,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨g,q,x,h,rfl,t⟩; exact ⟨g,q,h,t⟩
  rintro ⟨g,q,h,t⟩; exact ⟨g,q,_,h,rfl,t⟩
theorem price (u v a r c s m qs b p n) :
    (b,Result.priced p n) ∈ atMarket u v a r c s m qs ↔
    stage c s=true ∧ 0<m.quantity ∧ (b ∈ initial u v a c s ∨ b ∈ court u r c s) ∧
    p ∈ rates b m s qs ∧ (∀ w ∈ rates b m s qs, w=p) ∧ m.quantity*p=n := by
  rw [listed,definite]
theorem location (u v a r c s m qs b z) (p : c.special=none)
    (h : (b,z) ∈ atMarket u v a r c s m qs) :
    Venue.Legal u .all false c.venue b.place := by
  rcases ((listed ..).mp h).2.2.1 with h|h
  · obtain ⟨_,_,_,_,k,rfl⟩ := (main _ _ _ _ _ _ p).mp h
    exact k
  · obtain ⟨_,_,_,_,_,_,_,_,_,k,rfl⟩ := (judge ..).mp h
    exact k
theorem overriding (u v a c s b) (p : c.special=some b) :
    initial u v a c s=earlier v a c s := by simp [initial,p]
theorem noSubstitute (u v a r c s m qs b p n) (clean : c.special=none)
    (localPrice : (b,Result.priced p n) ∈ atMarket u v a r c s m qs) :
    ∃ q ∈ qs, q.item=m.product ∧ Venue.Legal u .all false c.venue q.place ∧
      q.place=b.place ∧ q.day=b.date ∧ q.currency=m.currency ∧ q.unitPrice=p := by
  obtain ⟨q,z,j,y,k,d,_,_,g⟩ := (quote_iff ..).mp ((price ..).mp localPrice).2.2.2.1
  exact ⟨q,z,j,by rw [y]; exact location _ _ _ _ _ _ _ _ _ _ clean localPrice,y,d,k,g⟩
end Dogma.Injury.Price.Market
