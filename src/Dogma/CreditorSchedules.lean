import Dogma.CreditorConditions
set_option autoImplicit false
namespace Dogma.Rank.Order.Pool.Terms

def upto : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1)::upto n

theorem upto_iff (a n : Nat) : a ∈ upto n ↔ a≤n := by
  induction n with
  | zero => simp [upto]
  | succ n ih =>
    simp only [upto,List.mem_cons,ih]
    omega



def sizes (q : Bool) (n limit : Nat) :=
  if q then [min limit n] else upto (min n limit)

theorem sizes_iff (q n k a) :
    a ∈ sizes q n k ↔ a≤n ∧ a≤k ∧ (q=true → a=min k n) := by
  cases q <;> simp [sizes,upto_iff] <;> omega

def allocate (q : Bool) : Nat → Schedule → List Rows
  | n, [] => if n=0 then [[]] else []
  | n, b::bs =>
    (sizes q n b.units).bind fun a =>
      (allocate q (n-a) bs).map (List.cons (b,a))

theorem allocate_iff (q n bs rows) :
    rows ∈ allocate q n bs ↔ rows.map Prod.fst=bs ∧ SplitOf q n rows := by
  induction bs generalizing n rows with
  | nil =>
    cases rows <;> by_cases h : n=0 <;> simp [allocate,h,SplitOf]
  | cons b bs ih =>
    rw [allocate]
    simp only [Joint.collect,List.mem_map,sizes_iff,ih]
    constructor
    · rintro ⟨a,⟨u,v,j⟩,rs,⟨k,s⟩,rfl⟩
      exact ⟨by simp [k],u,v,j,s⟩
    cases rows with
    | nil => simp
    | cons row rs =>
      obtain ⟨x,a⟩ := row
      simp only [List.map_cons,List.cons.injEq,SplitOf]
      rintro ⟨⟨rfl,e⟩,u,v,j,s⟩
      exact ⟨a,⟨u,v,j⟩,rs,⟨e,s⟩,rfl,rfl⟩



def selected (f : Person → Bool) : List Person → List Person
  | [] => []
  | p::ps => if p ∈ ps then selected f ps
    else if f p then p::selected f ps else selected f ps

theorem selected_iff (f ps k) :
    k ∈ selected f ps ↔ k ∈ ps ∧ f k=true := by
  induction ps with
  | nil => simp [selected]
  | cons p ps ih =>
    by_cases h : p ∈ ps
    · simp only [selected,if_pos h,ih,List.mem_cons]
      by_cases g : k=p
      · subst k; simp [h]
      simp [g]
    simp only [selected,if_neg h,List.mem_cons]
    cases a : f p <;> simp only [Bool.false_eq_true,if_false,if_true,List.mem_cons,ih] <;>
      by_cases g : k=p <;> simp [g,h,a]

theorem insensitive {h g : Person → Bool} {ps : List Person}
    (e : ∀ p ∈ ps, h p=g p) : selected h ps = selected g ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [selected,e p (.head _),ih (fun q j => e q (.tail _ j))]

def requests : List Person → List (List Person)
  | [] => [[]]
  | p::ps =>
    let ys := requests ps
    if p ∈ ps then ys else ys ++ ys.map (List.cons p)

theorem requests_iff (ps ks) : ks ∈ requests ps ↔ ∃ f, selected f ps=ks := by
  induction ps generalizing ks with
  | nil =>
    simp only [requests,List.mem_cons,List.not_mem_nil,or_false,selected]
    exact ⟨fun e => ⟨fun _ => false,e.symm⟩,fun ⟨_,e⟩ => e.symm⟩
  | cons p ps ih =>
    by_cases h : p ∈ ps
    · simp only [requests,selected,if_pos h,ih]
    simp only [requests,if_neg h,Joint.append,List.mem_map,ih]
    constructor
    · rintro (⟨f,rfl⟩|⟨_,⟨f,rfl⟩,rfl⟩)
      · refine ⟨fun a => if a=p then false else f a,?_⟩
        have same := insensitive (h:=fun a => if a=p then false else f a)
          (g:=f) (ps:=ps) (by intro a j; have ne : a ≠ p := fun e => h (e ▸ j); simp [ne])
        rw [selected,if_neg h,same]; simp
      · refine ⟨fun a => if a=p then true else f a,?_⟩
        have same := insensitive (h:=fun a => if a=p then true else f a)
          (g:=f) (ps:=ps) (by intro a j; have ne : a ≠ p := fun e => h (e ▸ j); simp [ne])
        rw [selected,if_neg h,same]; simp
    rintro ⟨f,rfl⟩
    cases y : f p
    · exact Or.inl ⟨f,by simp [selected,h,y]⟩
    · exact Or.inr ⟨selected f ps,⟨f,rfl⟩,by simp [selected,h,y]⟩

end Dogma.Rank.Order.Pool.Terms
