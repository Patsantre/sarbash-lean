import Dogma.LossValueTrials
import Dogma.PlaceRules


set_option autoImplicit false
namespace Dogma.Injury.Price
inductive Reach where | paragraph | sentence deriving DecidableEq, Repr
inductive AfterSuit where | freeze | payment deriving DecidableEq, Repr
inductive Event where
  | primary | redress | filed | adjudged
  | law | act | clause
  deriving DecidableEq, Repr
structure Basis where
  origin : Event
  place : Nat
  date : Nat
  deriving DecidableEq, Repr
structure Case where
  venue : Venue.Case
  performance : Option Moment
  receipt : Option Moment
  suit : Option Moment
  concluded : Option Moment
  grounds : Bool
  special : Option Basis
  deriving DecidableEq, Repr
def visible (s : Moment) (x : Option Moment) := x.filter fun d => d.through s
def useDay (a : AfterSuit) (paid suit : Option Moment) : Bool :=
  paid.any fun d => a==.payment || suit.all (fun f => d.through f)

def standard (v : Reading) (a : AfterSuit) (c : Case) (s : Moment) : Option (Event × Nat) :=
  let pay := visible s (if v==.explanation then c.performance else c.receipt)
  let f := visible s c.suit
  if useDay a pay f then pay.map (fun t => (if v==.explanation then .primary else .redress,t.day))
  else f.map (fun t => (.filed,t.day))

theorem courtDate (v a c s n) :
    standard v a c s=some (.filed,n) ↔
      useDay a (visible s (if v==.explanation then c.performance else c.receipt))
        (visible s c.suit)=false ∧ ∃ f, c.suit=some f ∧ f.through s=true ∧ f.day=n := by
  have filed : ∀ n, (visible s c.suit).map (fun t => (Event.filed,t.day))=some (.filed,n) ↔
      ∃ f, c.suit=some f ∧ f.through s=true ∧ f.day=n := by
    intro m
    cases c.suit with
    | none => simp [visible,Option.filter]
    | some f => cases e : f.through s <;> simp [visible,Option.filter,e]
  cases v <;> simp [standard] <;> split <;> rename_i h
  all_goals first | exact filed n | simp [h,Option.map_eq_some',filed]

def earlier (v : Reading) (a : AfterSuit) (c : Case) (s : Moment) : List Basis :=
  match c.special with
  | some b => if (b.origin==.law || b.origin==.act || b.origin==.clause) &&
      decide (b.date≤s.day) then [b] else []
  | none =>
    match standard v a c s with
    | none => []
    | some (k,d) => (Venue.place c.venue).map (fun p => ⟨k,p,d⟩)

def judicial (r : Reach) (c : Case) (s : Moment) : List Basis :=
  match c.suit,c.concluded with
  | some f,some j =>
    if f.through j && j.through s && c.grounds && (c.special.isNone || r==.sentence)
    then (Venue.place c.venue).map fun p => ⟨.adjudged,p,j.day⟩
    else []
  | _,_ => []
def bases (v a r c s) := earlier v a c s ++ judicial r c s

theorem on {α : Type} (x : α) (p : Prop) [Decidable p] (xs : List α) :
    x ∈ (if p then xs else []) ↔ p ∧ x ∈ xs := by by_cases h : p <;> simp [h]

theorem judgment (r c s b) : b ∈ judicial r c s ↔
    ∃ f j, c.suit=some f ∧ c.concluded=some j ∧ f.through j=true ∧ j.through s=true ∧
    c.grounds=true ∧ (c.special=none ∨ r=.sentence) ∧
    ∃ p, Venue.Legal .quote .all false c.venue p ∧ Basis.mk .adjudged p j.day=b := by
  have hn : c.special.isNone=true ↔ c.special=none := by cases c.special <;> simp
  cases u : c.suit <;> cases w : c.concluded <;>
    simp [judicial,u,w,on,hn,List.mem_map,Venue.place,Venue.answers_iff,and_assoc]

theorem ordinary (v a c s b) (p : c.special=none) : b ∈ earlier v a c s ↔
    ∃ k d, standard v a c s=some (k,d) ∧
      ∃ place, Venue.Legal .quote .all false c.venue place ∧ Basis.mk k place d=b := by
  simp [earlier,p]
  cases standard v a c s with
  | none => simp
  | some kd =>
    rcases kd with ⟨k,d⟩
    simp [List.mem_map,Venue.place,Venue.answers_iff]
    constructor
    · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩
    rintro ⟨a,y,⟨rfl,rfl⟩,h⟩; exact h

theorem alternative (v a c s b) :
    b ∈ bases v a .sentence c s ∧ b ∉ bases v a .paragraph c s ↔
      c.special≠none ∧ b ∈ judicial .sentence c s ∧ b ∉ earlier v a c s := by
  simp only [bases,Joint.append]
  cases h : c.special with
  | none =>
    have e : judicial .paragraph c s=judicial .sentence c s := by simp [judicial,h]
    simp [e]
    exact fun x h => x.resolve_left h
  | some b' =>
    have e : judicial .paragraph c s=[] := by
      cases u : c.suit <;> cases w : c.concluded <;> simp [judicial,h,u,w]
    simp [e]
    exact fun p q => False.elim (p q)
end Dogma.Injury.Price
