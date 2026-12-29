import Dogma.MainRelation




set_option autoImplicit false
namespace Dogma.Backing.Main
open Obligations.Security

structure Protection where
  rel : Relation
  paper : Paper

variable (x : File) (y : Protection)

def linked := y.rel.main == x.bond && attaches y.rel &&
  y.rel.method == y.paper.method && y.paper.securedId == x.bond.key

def Linked := y.rel.main=x.bond ∧ Tied y.rel ∧
  y.rel.method=y.paper.method ∧ y.paper.securedId=x.bond.key

theorem linked_iff : linked x y=true ↔ Linked x y := by
  simp only [linked,Linked,attaches_iff,Bool.and_eq_true,beq_iff_eq,and_assoc]

def entry := if linked x y then some y.paper.effective else none

theorem entry_iff (v) : entry x y=some v ↔ Linked x y ∧ y.paper.effective=v := by
  cases h : linked x y <;> simp [entry,←linked_iff,h]

structure Result where
  binding : Bool
  primary : Option Content
  attached : Option Bool
  deriving Repr, DecidableEq

def result (v : Bool) : Result :=
  ⟨v,if v then some (view x) else none,entry x y⟩

def inspect : List Result :=
  if ready x then x.binding.options.map (result x y) else []

def Proper (v : Bool) (c : Option Content) :=
  (v=true ∧ ∃ z, c=some z ∧ Described x z) ∨ (v=false ∧ c=none)

theorem proper_iff (v c) :
    (if v=true then some (view x) else none)=c ↔ Proper x v c := by
  cases v <;> simp [Proper,←view_iff,eq_comm]

theorem inspect_iff (v c a) :
    Result.mk v c a ∈ inspect x y ↔ Admissible x ∧ x.binding.allows v=true ∧
      Proper x v c ∧ entry x y=a := by
  cases h : ready x
  · simp [inspect,h,←ready_iff]
  simp only [inspect,h,if_true,List.mem_map,Evidence.option_iff,result,Result.mk.injEq,
    ←ready_iff,true_and,proper_iff]
  constructor
  · rintro ⟨_,u,rfl,w,l⟩
    exact ⟨u,w,l⟩
  · rintro ⟨u,w,l⟩
    exact ⟨v,u,rfl,w,l⟩

def contracts := (inspect x y).map fun r => (r.binding,r.primary)

theorem fate :
    contracts x y =
    if ready x then x.binding.options.map fun v =>
      (v,if v then some (view x) else none)
    else [] := by
  cases h : ready x <;> simp [contracts,inspect,h,List.map_map,result,Function.comp_def]

theorem unchanged (y' : Protection) : contracts x y = contracts x y' := by rw [fate,fate]

theorem contracts_iff (v c) : (v,c) ∈ contracts x y ↔
    Admissible x ∧ x.binding.allows v=true ∧ Proper x v c := by
  constructor
  · intro u
    obtain ⟨⟨k,z,a⟩,m,w⟩ := List.mem_map.mp u
    cases w
    obtain ⟨p,t,b,_⟩ := (inspect_iff ..).mp m
    exact ⟨p,t,b⟩
  · rintro ⟨p,t,b⟩
    exact List.mem_map.mpr ⟨⟨v,c,entry x y⟩,(inspect_iff ..).mpr ⟨p,t,b,rfl⟩,rfl⟩

theorem status_iff (v) :
    (∃ c, (v,c) ∈ contracts x y) ↔ Admissible x ∧ x.binding.allows v=true := by
  constructor
  · rintro ⟨c,m⟩
    exact ((contracts_iff ..).mp m).imp_right And.left
  · rintro ⟨p,q⟩
    exact ⟨_,(contracts_iff ..).mpr ⟨p,q,(proper_iff ..).mp rfl⟩⟩

theorem loss (z) :
    Result.mk true (some z) (some false) ∈ inspect x y ↔
    Admissible x ∧ x.binding.allows true=true ∧ Described x z ∧
      Linked x y ∧ y.paper.effective=false := by
  simp [inspect_iff,Proper,entry_iff]

theorem survives (b) :
    (∃ z : Content, Result.mk true (some z) (some false) ∈ inspect x y ∧ z.demand=some b) ↔
    Admissible x ∧ x.binding.allows true=true ∧ Linked x y ∧ y.paper.effective=false ∧
      x.due.through x.cut=true ∧ ∃ n, Received x.bond x.cut x.events n ∧
        n<x.bond.units ∧ b={x.bond with units:=x.bond.units-n} := by
  simp only [loss,←view_iff,←claim_iff]
  constructor
  · rintro ⟨_,⟨h,a,rfl,p,q⟩,k⟩
    exact ⟨h,a,p,q,k⟩
  · rintro ⟨h,a,p,q,k⟩
    exact ⟨_,⟨h,a,rfl,p,q⟩,k⟩

theorem noReserve (p : Debt) (e : y.paper.effective=false) : available y.paper p=0 := by
  by_cases h : 0<available y.paper p
  · have u := ((canUse y.paper p _ h).mp (Nat.le_refl _)).1.1
    simp [e] at u
  · omega

end Dogma.Backing.Main
