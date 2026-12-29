import Dogma.ReturnAsset
set_option autoImplicit false
namespace Dogma.Backing.Return.AssetReturn
open Obligations.Security

def options : Option Bool → List Bool
  | some b => [b]
  | none => [true,false]

theorem options_iff (x : Option Bool) (b : Bool) :
    b ∈ options x ↔ x=none ∨ x=some b := by
  cases x <;> cases b <;> simp [options,eq_comm]



def forks (r : Request) :=
  (options r.property).bind fun asset =>
    (options r.related).map fun cause => asset && cause

def Fits (r : Request) (b : Bool) :=
  ∃ a c, (r.property=none ∨ r.property=some a) ∧
    (r.related=none ∨ r.related=some c) ∧ (a && c)=b

private theorem memBind (l : List Bool) (f : Bool → List Bool) (b : Bool) :
    b ∈ l.bind f ↔ ∃ a ∈ l, b ∈ f a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    change b ∈ f x ++ xs.bind f ↔ _
    have ap (p q : List Bool) : b ∈ p ++ q ↔ b ∈ p ∨ b ∈ q := by
      induction p with
      | nil => simp
      | cons y ys hyp => simp [hyp,or_assoc]
    simp [ap,ih]

theorem forks_iff (r : Request) (b : Bool) : b ∈ forks r ↔ Fits r b := by
  simp only [forks,memBind,List.mem_map,options_iff,Fits]
  constructor
  · rintro ⟨a,ha,c,hc,eq⟩
    exact ⟨a,c,ha,hc,eq⟩
  · rintro ⟨a,c,ha,hc,eq⟩
    exact ⟨a,ha,c,hc,eq⟩

theorem yes (r : Request) : Fits r true ↔
    (r.property=none ∨ r.property=some true) ∧ (r.related=none ∨ r.related=some true) := by
  simp [Fits]

theorem no (r : Request) : Fits r false ↔ r.property≠some true ∨ r.related≠some true := by
  rw [←forks_iff]
  cases h : r.property with
  | none => cases g : r.related <;> simp [forks,options,h,g]
  | some a =>
    cases g : r.related with
    | none => cases a <;> simp [forks,options,h,g]
    | some c => cases a <;> cases c <;> simp [forks,options,h,g]


def variants (r : Request) : List Bool :=
  if true ∈ forks r then (if false ∈ forks r then [true,false] else [true])
  else (if false ∈ forks r then [false] else [])

theorem variants_iff (r b) : b ∈ variants r ↔ Fits r b := by
  rw [←forks_iff]
  cases b <;> by_cases h : true ∈ forks r <;> by_cases j : false ∈ forks r <;>
    simp [variants,h,j]

theorem distinct (r) : variants r = [true] ∨ variants r = [false] ∨
    variants r = [true,false] := by
  have h : true ∈ forks r ∨ false ∈ forks r := by
    rw [forks_iff, forks_iff,yes,no]
    by_cases x : r.property=some true <;> by_cases y : r.related=some true <;> simp [x,y]
  unfold variants
  split <;> split <;> simp_all

def held (v : Reading) (r : Request) (p : Debt) (b : Bool) : Obligations.Security.Backing :=
  if b then (adjust v p r.note.conditions).backing p else .absent



def read (v : Reading) (r : Request) :=
  if r.note.named=r.lane.terms then
    (duty r).map fun p => (variants r).map fun b => (b,p,held v r p b)
  else none

def Observed (v : Reading) (r : Request) (b : Bool) (p : Debt)
    (z : Obligations.Security.Backing) :=
  ∃ answer, read v r=some answer ∧ (b,p,z) ∈ answer

theorem read_iff (v r b p z) : Observed v r b p z ↔
    r.note.named=r.lane.terms ∧ Claim r p ∧ Fits r b ∧ held v r p b=z := by
  unfold Observed read
  by_cases h : r.note.named=r.lane.terms
  · simp only [if_pos h,h,true_and,←duty_iff]
    cases duty r <;> simp [variants_iff]
    constructor
    · rintro ⟨a,ha,rfl,rfl,x⟩
      exact ⟨rfl,ha,x⟩
    · rintro ⟨rfl,hb,x⟩
      exact ⟨b,hb,rfl,rfl,x⟩
  · simp [h]

theorem covered (v r b p n) :
    Observed v r b p (.accessory .restitution n) ↔
    r.note.named=r.lane.terms ∧ Claim r p ∧ b=true ∧
    (r.property=none ∨ r.property=some true) ∧ (r.related=none ∨ r.related=some true) ∧
    Current (adjust v p r.note.conditions) p ∧
    (adjust v p r.note.conditions).method≠.independentGuarantee ∧
    0<n ∧ Amount (adjust v p r.note.conditions) p n := by
  rw [read_iff]
  cases b
  · simp [held]
  · by_cases h : Claim r p
    · have q := h.2.2.2.2.2.1
      simp [held,accessory,h,yes,q,and_assoc]
    · simp [h]

theorem noExcess (v r b p n) (h : Observed v r b p (.accessory .restitution n)) :
    0 < n ∧ n + paid r.lane r.cut ≤ received r.lane r.cut ∧
    (∀ c, (adjust v p r.note.conditions).principalLimit=some c → n≤c) := by
  obtain ⟨_,h,_,_,_,_,_,pos,le,cap,_⟩ := (covered ..).mp h
  exact ⟨pos,Nat.le_trans (Nat.add_le_add_right le _) (Nat.le_of_eq h.2.2.2.2.2.2.1),cap⟩

theorem keepsOld (r : Request) (v : Reading) (m : Nat) (z : Obligations.Security.Backing)
    (kind : r.inKind=some true) (asset : Asset r.lane.terms.object)
    (classified : r.property=some true) (related : r.related=some true) :
    (∃ p, Observed v r true p z) ↔
      collateral v r.lane r.note r.cut false m r.deadline r.lane.terms = some z := by
  simp only [read_iff,←duty_iff,prior r kind asset m,yes,classified,related,held,
    collateral,true_and,or_true,and_true,if_true,Option.map_eq_some']
  by_cases h : r.note.named=r.lane.terms <;> simp [h]

end Dogma.Backing.Return.AssetReturn
