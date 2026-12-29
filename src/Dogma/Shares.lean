import Dogma.Plural
set_option autoImplicit false
namespace Dogma.Plural

abbrev Table := List (Person × Nat)
def sum : Table → Nat
  | [] => 0
  | (_,n)::xs => n + sum xs

def find : Table → Person → Option Nat
  | [],_ => none
  | (p,n)::xs,q => if p = q then some n else find xs q

theorem find_iff (xs : Table) (p : Person) (n : Nat)
    (ok : Many.Distinct (xs.map Prod.fst)) :
    find xs p = some n ↔ (p,n) ∈ xs := by
  induction xs with
  | nil => simp [find]
  | cons x xs ih =>
    obtain ⟨x,m⟩ := x
    cases ok with
    | cons fresh later =>
      by_cases h : x = p
      · subst x
        have w : (p,n) ∉ xs := fun g => fresh (List.mem_map.mpr ⟨(p,n),g,rfl⟩)
        simp [find,w]; exact eq_comm
      · simp [find,h,Ne.symm h,ih later]

theorem paid_le (xs : Table) (p : Person) (n : Nat)
    (h : (p,n) ∈ xs) : n ≤ sum xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    obtain ⟨q,m⟩ := a
    rcases List.mem_cons.mp h with b|b
    · cases b; simp [sum]; omega
    · have w := ih b; simp only [sum]; omega

def divided (f : File) (s : SideKind) (xs : Table) :=
  wellFormed f && xs.map Prod.fst == (f.side s).ids && sum xs == f.face

def Division (f : File) (s : SideKind) (xs : Table) :=
  Frame f ∧ xs.map Prod.fst = (f.side s).ids ∧ sum xs = f.face

theorem divided_iff (f : File) (s : SideKind) (xs : Table) :
    divided f s xs = true ↔ Division f s xs := by simp [divided,Division,frame_iff,and_assoc]

def equalTable (ids : List Person) (amount : Nat) := ids.map (fun p => (p,amount))

theorem computed (ids : List Person) (n : Nat) :
    (equalTable ids n).map Prod.fst = ids ∧ sum (equalTable ids n) = n * ids.length := by
  induction ids with
  | nil => simp [equalTable,sum]
  | cons p ps ih =>
    change (p :: (equalTable ps n).map Prod.fst) = p::ps ∧
      n + sum (equalTable ps n) = n * (p::ps).length
    simp [ih,Nat.mul_succ,Nat.add_comm]

def allocation (f : File) (s : SideKind) (xs : Option Table) : Option Table := do
  let items ← match xs with
    | some ys => some ys
    | none => (Ratio.mk f.face (f.side s).ids.length).integer.map (equalTable (f.side s).ids)
  if divided f s items then some items else none

def Agrees (f : File) (s : SideKind) (xs : Option Table) (items : Table) :=
  Division f s items ∧
    (xs = some items ∨ (xs = none ∧ ∃ n, n * (f.side s).ids.length = f.face ∧
      equalTable (f.side s).ids n = items))

theorem allocation_iff (f : File) (s : SideKind) (xs : Option Table) (items : Table) :
    allocation f s xs = some items ↔ Agrees f s xs items := by
  have pos : 0 < (f.side s).ids.length := Nat.zero_lt_succ _
  have map (x : Option Nat) (g : Nat → Table) :
      x.map g = some items ↔ ∃ n, x = some n ∧ g n = items := by cases x <;> simp
  cases xs with
  | none =>
    simp [allocation,Agrees,map,integer_iff,pos,divided_iff]
    exact and_comm
  | some val =>
    simp [allocation,Agrees,divided_iff]
    rintro rfl
    exact Iff.rfl

def amount (f : File) (s : SideKind) (xs : Option Table) (p : Person) :=
  (allocation f s xs).bind (fun ys => find ys p)

theorem amount_iff (f : File) (s : SideKind) (xs : Option Table) (p : Person) (n : Nat) :
    amount f s xs p = some n ↔ ∃ ys, Agrees f s xs ys ∧ (p,n) ∈ ys := by
  have valid (ys : Table) (h : Agrees f s xs ys) : Many.Distinct (ys.map Prod.fst) := by
    rw [h.1.2.1]
    cases s with
    | payers => exact h.1.1.1
    | holders => exact h.1.1.2.1
  simp only [amount,Option.bind_eq_some,allocation_iff]
  exact ⟨fun ⟨ys,h,a⟩ => ⟨ys,h,(find_iff _ _ _ (valid ys h)).mp a⟩,
    fun ⟨ys,h,a⟩ => ⟨ys,h,(find_iff _ _ _ (valid ys h)).mpr a⟩⟩

theorem bound (f : File) (s : SideKind) (xs : Option Table) (p : Person) (n : Nat)
    (a : amount f s xs p = some n) : p ∈ (f.side s).ids ∧ n ≤ f.face := by
  obtain ⟨ys,h,m⟩ := (amount_iff _ _ _ _ _).mp a
  rw [←h.1.2.1,←h.1.2.2]
  exact ⟨List.mem_map.mpr ⟨(p,n),m,rfl⟩,paid_le _ _ _ m⟩

end Dogma.Plural
