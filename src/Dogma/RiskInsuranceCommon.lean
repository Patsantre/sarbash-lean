import Dogma.RiskInsurance



set_option autoImplicit false
namespace Dogma.Indemnify.Increase.Insurance.Common

structure Action where
  id : Key
  time : Moment
  accessible : Bool
  reasonable : Bool
  degree : Redress.Fault.Degree
  articles : List Part
  deriving DecidableEq, Repr

def consistent (a : Action) :=
  !a.articles.isEmpty && a.articles.all fun x =>
    x.measure==a.time && x.accessible==a.accessible && x.reasonable==a.reasonable &&
      x.degree==a.degree

def allowed (a : Action) (b : Bool) := a.articles.all fun x => x.omitted.allows b
def options (a : Action) := [false,true].filter (allowed a)
theorem shared (a b) : b ∈ options a ↔ ∀ x ∈ a.articles, x.omitted.allows b=true := by
  cases b <;> simp [options,List.mem_filter,allowed,List.all_eq_true]

def released (b : Bool) : List Part → Nat
  | [] => 0
  | x::xs => release x b+released b xs

def sums : List Action → List Nat
  | [] => [0]
  | a::as' => (options a).bind fun b =>
      (sums as').map fun n => released b a.articles+n

inductive Plan : List Action → Nat → Prop
  | nil : Plan [] 0
  | cons {a : Action} {b as' n} :
      (∀ x ∈ a.articles, x.omitted.allows b=true) → Plan as' n →
      Plan (a::as') (released b a.articles+n)

theorem every (as' n) : n ∈ sums as' ↔ Plan as' n := by
  induction as' generalizing n with
  | nil =>
    simp [sums]
    exact ⟨fun h => h.symm ▸ Plan.nil,fun h => by cases h;rfl⟩
  | cons a rest ih =>
    simp only [sums,Joint.collect,List.mem_map,shared,ih]
    constructor
    · rintro ⟨b,p,m,q,rfl⟩
      exact .cons p q
    intro k
    cases k with
    | @cons _ b _ m p q => exact ⟨b,p,m,q,rfl⟩

def entries : List Action → List Part
  | [] => []
  | a::rest => a.articles ++ entries rest

theorem extend (xs b ys n) (s : ∀ x ∈ xs, x.omitted.allows b=true)
    (q : Account ys n) : Account (xs ++ ys) (released b xs+n) := by
  induction xs with
  | nil => simpa [released] using q
  | cons x tail ih =>
    simp only [List.cons_append,released,Nat.add_assoc]
    exact .item (s x (by simp)) (ih fun y h => s y (List.mem_cons_of_mem _ h))

theorem restricted (as' n) (h : Plan as' n) : Account (entries as') n := by
  induction h with
  | nil => exact .empty
  | cons k _ ih => exact extend _ _ _ _ k ih

def readyFor (e : Event) (as' : List Action) :=
  ready e (entries as') && Many.distinct (as'.map Action.id) && as'.all consistent

def decideOn (e as') :=
  if readyFor e as' then (sums as').map fun n => (n,damage (entries as')-n) else []

theorem calculated (e as' n m) :
    (n,m) ∈ decideOn e as' ↔ readyFor e as'=true ∧ Plan as' n ∧
      n+m=damage (entries as') := by
  cases h : readyFor e as'
  · simp [decideOn,h]
  simp only [decideOn,h,if_true,List.mem_map,every,Prod.mk.injEq,true_and]
  constructor
  · rintro ⟨_,p,rfl,rfl⟩
    have u := maximum _ _ (restricted _ _ p)
    exact ⟨p,by omega⟩
  rintro ⟨p,r⟩
  exact ⟨n,p,rfl,by omega⟩

theorem contained (e as' n m) (h : (n,m) ∈ decideOn e as') :
    (n,m) ∈ amounts e (entries as') := by
  obtain ⟨q,p,r⟩ := (calculated ..).mp h
  simp only [readyFor,Bool.and_eq_true] at q
  exact (Insurance.exact ..).mpr ⟨q.1.1,restricted _ _ p,r⟩

theorem one (e a n m) : (n,m) ∈ decideOn e [a] ↔
    readyFor e [a]=true ∧ (∃ b, (∀ x ∈ a.articles,x.omitted.allows b=true) ∧
      n=released b a.articles) ∧ n+m=damage a.articles := by
  rw [calculated]
  simp only [entries,List.append_nil,← every,sums,Joint.collect,shared,List.mem_map,
    List.mem_cons,List.not_mem_nil,or_false,exists_eq_left,Nat.add_zero]
  constructor
  · rintro ⟨r,⟨b,h,k⟩,q⟩; exact ⟨r,⟨b,h,k.symm⟩,q⟩
  rintro ⟨r,⟨b,h,k⟩,q⟩; exact ⟨r,⟨b,h,k.symm⟩,q⟩
end Dogma.Indemnify.Increase.Insurance.Common
