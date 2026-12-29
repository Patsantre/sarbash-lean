import Dogma.RiskOrders



set_option autoImplicit false
namespace Dogma.Indemnify.Increase.Insurance
structure Event where
  key : Key
  insurer : Person
  insured : Person
  currency : Key
  occurred : Moment
  seen : Moment
  deriving Repr, DecidableEq
structure Part where
  id : Key
  item : Key
  event : Key
  actor : Person
  currency : Key
  measure : Moment
  lossAt : Moment
  known : Moment
  accessible : Bool
  reasonable : Bool
  omitted : Evidence
  degree : Redress.Fault.Degree
  caused : Nat
  amount : Nat
  deriving Repr, DecidableEq

def belongs (e : Event) (x : Part) :=
  x.event==e.key && x.actor==e.insured && x.currency==e.currency &&
  e.occurred.through x.measure && x.measure.through x.lossAt &&
  x.lossAt.through x.known && x.known.through e.seen &&
  x.omitted != Evidence.conflict && decide (0<x.amount ∧ x.caused≤x.amount)

def ready (e : Event) (xs : List Part) :=
  e.insurer != e.insured && e.occurred.through e.seen &&
    Many.distinct (xs.map Part.id) && Many.distinct (xs.map Part.item) && xs.all (belongs e)

def release (x : Part) (b : Bool) :=
  insurance x.accessible x.reasonable b x.degree x.caused x.amount

def variants : List Part → List Nat
  | [] => [0]
  | x::xs => x.omitted.options.bind fun b =>
      (variants xs).map fun n => release x b+n

inductive Account : List Part → Nat → Prop
  | empty : Account [] 0
  | item {x : Part} {b xs n} : x.omitted.allows b=true → Account xs n →
      Account (x::xs) (release x b+n)

theorem all (xs n) : n ∈ variants xs ↔ Account xs n := by
  induction xs generalizing n with
  | nil =>
    simp [variants]
    exact ⟨fun e => e.symm ▸ Account.empty,fun h => by cases h;rfl⟩
  | cons x xs ih =>
    simp only [variants,Joint.collect,List.mem_map,Evidence.option_iff,ih]
    constructor
    · rintro ⟨b,k,y,h,rfl⟩
      exact .item k h
    intro h
    cases h with
    | @item _ b _ y v m => exact ⟨b,v,y,m,rfl⟩

def damage : List Part → Nat
  | [] => 0
  | x::xs => x.amount+damage xs

theorem maximum (xs n) (h : Account xs n) : n≤damage xs := by
  induction h with
  | empty => exact Nat.le_refl _
  | @item x b xs n _ _ ih =>
    simp only [damage,release,insurance]
    split <;> omega

def amounts (e xs) :=
  if ready e xs then (variants xs).map fun n => (n,damage xs-n) else []

theorem exact (e xs n m) :
    (n,m) ∈ amounts e xs ↔ ready e xs=true ∧ Account xs n ∧ n+m=damage xs := by
  cases r : ready e xs
  · simp [amounts,r]
  simp only [amounts,r,if_true,List.mem_map,all,Prod.mk.injEq,true_and]
  constructor
  · rintro ⟨_,v,rfl,rfl⟩
    have k := maximum _ _ v
    exact ⟨v,by omega⟩
  rintro ⟨v,k⟩
  exact ⟨n,v,rfl,by omega⟩

theorem caused (e x n m) (pos : 0<n) :
    (n,m) ∈ amounts e [x] ↔ ready e [x]=true ∧ x.accessible=true ∧ x.reasonable=true ∧
      x.omitted.allows true=true ∧ x.degree=.deliberate ∧ x.caused=n ∧ n+m=x.amount := by
  rw [exact,← all]
  simp only [variants,Joint.collect,Evidence.option_iff,List.mem_map,List.mem_cons,
    List.not_mem_nil,or_false,exists_eq_left,Nat.add_zero,damage,release,insurer _ _ _ _ _ _ _ pos]
  by_cases p : ready e [x]=true
  · have t : x.caused≤x.amount := by simp [ready,belongs] at p;exact p.2.2.2
    simp [Nat.min_eq_right t,p,and_assoc,and_left_comm,and_comm]
  simp [p]
end Dogma.Indemnify.Increase.Insurance
