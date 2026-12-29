import Dogma.Performance



set_option autoImplicit false
namespace Dogma.Position

inductive Interest where | property | personal | other
  deriving Repr, DecidableEq

structure Relation where
  subject : Interest
  equalTerms : Bool
  autonomous : Bool
  separateAssets : Bool
  anotherRule : Evidence
  deriving Repr, DecidableEq

def civil (x : Relation) : Bool :=
  x.subject != .other && x.equalTerms && x.autonomous && x.separateAssets

def legal (x : Relation) : Evidence :=
  if civil x then .yes else x.anotherRule

theorem civil_iff (x : Relation) :
    civil x = true ↔ (x.subject = .property ∨ x.subject = .personal) ∧
      x.equalTerms = true ∧ x.autonomous = true ∧ x.separateAssets = true := by
  cases h : x.subject <;> simp [civil,h,and_assoc]

theorem regulated_iff (x : Relation) :
    legal x = .yes ↔ civil x = true ∨ x.anotherRule = .yes := by
  cases h : civil x <;> simp [legal,h]

theorem outer_region :
    legal ⟨.personal,true,true,true,.unknown⟩ = .yes ∧
    legal ⟨.property,true,true,true,.unknown⟩ = .yes ∧
    legal ⟨.property,false,true,true,.unknown⟩ = .unknown ∧
    legal ⟨.other,false,true,true,.no⟩ = .no ∧
    legal ⟨.other,false,true,true,.yes⟩ = .yes := by decide

inductive Opponents where
  | absolute
  | relative (first : Person) (others : List Person)
  deriving DecidableEq, Repr

def addressed : Opponents → Person → Bool
  | .absolute,_ => true
  | .relative x xs,p => p == x || xs.any (· == p)

theorem scope_iff (x p : Person) (xs : List Person) :
    addressed (.relative x xs) p = true ↔ p = x ∨ p ∈ xs := by
  simp [addressed,List.any_eq_true]

theorem absolute (p : Person) : addressed .absolute p = true := rfl



theorem dynamics (p q : Person) (diff : p ≠ q) :
    addressed .absolute p = addressed .absolute q ∧
    addressed (.relative p []) p ≠ addressed (.relative p []) q := by
  simp [addressed,Ne.symm diff]




structure Identity where
  debtor : Person
  holder : Person
  lawException : Bool := false
  natureException : Bool := false
  deriving Repr, DecidableEq

def merged (v : Identity) :=
  v.debtor == v.holder && !v.lawException && !v.natureException

theorem merger_iff (v : Identity) :
    merged v = true ↔ v.debtor = v.holder ∧
    v.lawException = false ∧ v.natureException = false := by
  simp [merged,and_assoc]

def assign (b : Bond) (v : Identity) :=
  {b with debtor := v.debtor,creditor := v.holder}

def resolved (b : Bond) (possibilities : List Identity) :=
  possibilities.map fun v => (assign b v,merged v)

theorem resolved_iff (b : Bond) (ps : List Identity) (a : Bond) (ends : Bool) :
    (a,ends) ∈ resolved b ps ↔ ∃ v ∈ ps, assign b v = a ∧
      (ends = true ↔ v.debtor = v.holder ∧
      v.lawException = false ∧ v.natureException = false) := by
  simp only [resolved,List.mem_map,Prod.mk.injEq,←merger_iff]
  have e : ∀ c : Bool, c = ends ↔ (ends = true ↔ c = true) := by
    intro c; cases c <;> cases ends <;> decide
  simp only [← e]

theorem uncertainty (b : Bond) :
    resolved b [⟨10,20,false,false⟩,⟨10,30,false,false⟩] =
      [({b with debtor := 10,creditor := 20},false),
       ({b with debtor := 10,creditor := 30},false)] ∧
    resolved b [] = [] := ⟨rfl,rfl⟩

theorem merger_examples :
    merged ⟨10,10,false,false⟩ = true ∧
    merged ⟨10,10,true,false⟩ = false ∧
    merged ⟨10,10,false,true⟩ = false ∧
    merged ⟨10,20,false,false⟩ = false := by decide

theorem these_are_not_empty_roles (b : Bond) (ps : List Identity) :
    (∃ a ends k d, (a,ends) ∈ resolved b ps ∧ Owes a d k a.conduct a.object a.units) ↔
    ∃ p, p ∈ ps := by
  constructor
  · rintro ⟨a,ends,_,_,hp,_⟩
    obtain ⟨v,m,_⟩ := (resolved_iff _ _ _ _).mp hp
    exact ⟨v,m⟩
  · rintro ⟨v,h⟩
    obtain ⟨k,d,hw,_⟩ := two_roles (assign b v)
    exact ⟨assign b v,merged v,k,d,List.mem_map.mpr ⟨v,h,rfl⟩,hw⟩

end Dogma.Position
