import Dogma.MercyRecords
import Dogma.LateTrials
set_option autoImplicit false
namespace Dogma.Impediment




structure Route where
  obligation : Key
  deal : Deal
  deliverTo : Person
  who : Person
  object : Object
  possible : Bool
  legal : Bool
  cost : Nat
  deriving Repr, DecidableEq

def fits (b : Bond) (personal : Bool) (x : Route) :=
  x.obligation==b.key && x.deal==b.deal && x.deliverTo==b.creditor &&
  (x.who==b.debtor || !personal) && x.object==b.object && x.possible && x.legal

def Meets (b : Bond) (p : Bool) (x : Route) :=
  x.obligation=b.key ∧ x.deal=b.deal ∧ x.deliverTo=b.creditor ∧
  (x.who=b.debtor ∨ p=false) ∧ x.object=b.object ∧ x.possible=true ∧ x.legal=true

theorem means (b p x) : fits b p x=true ↔ Meets b p x := by
  simp [fits,Meets,and_assoc]

def existsWay (b : Bond) (p : Bool) (xs : List Route) (complete : Bool) :=
  if xs.any (fits b p) then Evidence.yes else if complete then .no else .unknown

theorem proven (b p xs c) :
    existsWay b p xs c=.yes ↔ ∃ x ∈ xs, Meets b p x := by
  have a : xs.any (fits b p)=true ↔ ∃ x ∈ xs, Meets b p x := by
    simp only [List.any_eq_true,means]
  rw [←a];unfold existsWay;split <;> cases c <;> simp_all

theorem excluded (b p xs c) :
    existsWay b p xs c=.no ↔ c=true ∧ ¬∃ x ∈ xs, Meets b p x := by
  rw [←proven b p xs c];unfold existsWay;split <;> cases c <;> simp

theorem detour (b p x xs c n) (h : Meets b p x) :
    existsWay b p ({x with cost:=n}::xs) c=.yes := by
  exact (proven ..).mpr ⟨_,List.mem_cons_self _ _,h⟩



structure Scenario where
  self : Bool
  carrier : Bool
  permanent : Bool
  deriving Repr, DecidableEq

def blocked (s : Scenario) := !s.self && !s.carrier && s.permanent

theorem obstacle (s) :
    blocked s=true ↔ s.self=false ∧ s.carrier=false ∧ s.permanent=true := by
  simp [blocked,and_assoc]

def grid (a b c : Evidence) :=
  a.options.bind fun x => b.options.bind fun y => c.options.map fun z => Scenario.mk x y z

theorem grid_iff (s a b c) :
    s ∈ grid a b c ↔ a.allows s.self=true ∧ b.allows s.carrier=true ∧ c.allows s.permanent=true := by
  cases s
  simp [grid,Joint.collect,List.mem_map,Evidence.option_iff,and_assoc]
  constructor
  · rintro ⟨_,k,_,u,_,v,rfl,rfl,rfl⟩;exact ⟨k,u,v⟩
  · rintro ⟨x,y,z⟩;exact ⟨_,x,_,y,_,z,rfl,rfl,rfl⟩

def bound (xs : List Scenario) := Evidence.conclude xs (fun s => !blocked s)

theorem admission (xs u) :
    (bound xs).allows u=true ↔ ∃ s ∈ xs, (s.self || s.carrier || !s.permanent)=u := by
  rw [bound,Evidence.conclude_iff]
  have g (s : Scenario) : (!blocked s)=(s.self || s.carrier || !s.permanent) := by
    cases s with | mk a b c => cases a <;> cases b <;> cases c <;> rfl
  simp only [g]

theorem allBlocked (xs) :
    bound xs=.no ↔ (∃ x, x ∈ xs) ∧ ∀ x ∈ xs,
      x.self=false ∧ x.carrier=false ∧ x.permanent=true := by
  have u (e : Evidence) : e=.no ↔ e.allows false=true ∧ ¬e.allows true=true := by
    cases e <;> decide
  rw [u,admission,admission]
  simp only [Bool.or_eq_true,Bool.not_eq_true]
  constructor
  · rintro ⟨⟨x,h,_⟩,w⟩
    refine ⟨⟨x,h⟩,?_⟩
    intro s hs
    have k := fun y => w ⟨s,hs,y⟩
    cases a : s.self <;> cases b : s.carrier <;> cases c : s.permanent <;> simp [a,b,c] at *
  · rintro ⟨⟨x,h⟩,g⟩
    refine ⟨⟨x,h,?_⟩,?_⟩
    · obtain ⟨a,b,c⟩ := g x h;simp [a,b,c]
    · rintro ⟨s,hs,t⟩;obtain ⟨a,b,c⟩ := g s hs;simp [a,b,c] at t

def trial (a b c : Evidence) :=
  let e := bound (grid a b c)
  e.options.map (fun y => [(e== .unknown).toNat,y.toNat,y.toNat])

theorem completeTable (a b c : Evidence) (r) :
    r ∈ trial a b c ↔ ∃ s : Scenario, (a.allows s.self=true ∧ b.allows s.carrier=true ∧
      c.allows s.permanent=true) ∧
      let y := s.self || s.carrier || !s.permanent
      r=[(bound (grid a b c)== .unknown).toNat,y.toNat,y.toNat] := by
  simp only [trial,List.mem_map,Evidence.option_iff,admission,grid_iff]
  constructor
  · rintro ⟨_,⟨s,h,rfl⟩,e⟩;exact ⟨s,h,e.symm⟩
  · rintro ⟨s,h,e⟩;exact ⟨_,⟨s,h,rfl⟩,e.symm⟩
end Dogma.Impediment
