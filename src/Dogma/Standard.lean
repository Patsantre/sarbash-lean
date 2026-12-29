import Dogma.Performance



set_option autoImplicit false
namespace Dogma.Standard

inductive Source where
  | term | law | other | custom | ordinary
  deriving DecidableEq, Repr

def Source.primary : Source → Bool
  | .term | .law | .other => true
  | _ => false

structure Rule where
  source : Source
  n : Nat
  deriving DecidableEq, Repr

def Primary (r : Rule) : Prop :=
  r.source = .term ∨ r.source = .law ∨ r.source = .other

theorem primary_iff (r : Rule) : r.source.primary = true ↔ Primary r := by
  cases r with | mk s n => cases s <;> simp [Source.primary,Primary]

def program (xs : List Rule) : List Rule :=
  if xs.any (·.source.primary) then xs.filter (·.source.primary) else xs

def Governs (xs : List Rule) (r : Rule) :=
  r ∈ xs ∧ (Primary r ∨ ∀ a ∈ xs, ¬ Primary a)

theorem select_iff (xs : List Rule) (r : Rule) :
    r ∈ program xs ↔ Governs xs r := by
  simp only [program,Governs,List.any_eq_true,primary_iff]
  split
  · next hx =>
      rw [List.any_eq_true] at hx
      simp only [primary_iff] at hx
      obtain ⟨a,ha,pa⟩ := hx
      simp only [List.mem_filter,primary_iff]
      exact ⟨fun h => ⟨h.1,.inl h.2⟩,fun ⟨h,p⟩ =>
        ⟨h,p.resolve_right (fun f => f a ha pa)⟩⟩
  · next hx =>
      rw [List.any_eq_true] at hx
      simp only [primary_iff] at hx
      exact ⟨fun h => ⟨h,.inr (fun a ha pa => hx ⟨a,ha,pa⟩)⟩,And.left⟩

inductive Reading where
  | alternative | together
  deriving DecidableEq, Repr

def cumulative (v : Reading) (xs : List Rule) :=
  v == .together || xs.any (·.source.primary)

def Cumulative (v : Reading) (xs : List Rule) :=
  v = .together ∨ ∃ r ∈ xs, Primary r

theorem cumulative_iff (v : Reading) (xs : List Rule) :
    cumulative v xs = true ↔ Cumulative v xs := by
  simp [cumulative,Cumulative,List.any_eq_true,primary_iff]



def possibilities (v : Reading) (xs : List Rule) : List Nat :=
  let rs := program xs
  let values := rs.map (·.n)
  if cumulative v xs then values.filter (fun n => rs.all (·.n == n)) else values

def Allowed (v : Reading) (xs : List Rule) (n : Nat) :=
  (∃ r, Governs xs r ∧ r.n = n) ∧
    (Cumulative v xs → ∀ r, Governs xs r → r.n = n)

theorem possible_iff (v : Reading) (xs : List Rule) (n : Nat) :
    n ∈ possibilities v xs ↔ Allowed v xs n := by
  simp only [possibilities,Allowed,cumulative_iff]
  split
  · next h =>
      rw [cumulative_iff] at h
      simp [List.mem_filter,List.mem_map,List.all_eq_true,select_iff,h]
  · next h =>
      rw [cumulative_iff] at h
      simp [List.mem_map,select_iff,h]

def response (v : Reading) (xs : List Rule) (n : Nat) : Evidence :=
  if xs.isEmpty then .unknown
  else if (possibilities v xs).isEmpty then .conflict
  else if n ∈ possibilities v xs then .yes else .no

theorem correct_iff (v : Reading) (xs : List Rule) (n : Nat) :
    response v xs n = .yes ↔ Allowed v xs n := by
  rw [← possible_iff]
  unfold response
  cases xs with
  | nil => cases v <;> simp [List.isEmpty,possibilities,program,cumulative,List.any]
  | cons x xs =>
    simp only [List.isEmpty,Bool.false_eq_true,if_false]
    cases possibilities v (x::xs) with
    | nil => simp [List.isEmpty]
    | cons a ys => by_cases hn : n = a <;> simp [List.isEmpty,hn]

theorem clash_iff (v : Reading) (xs : List Rule) (n : Nat) :
    response v xs n = .conflict ↔ xs ≠ [] ∧ ¬ ∃ k, Allowed v xs k := by
  simp only [response,← possible_iff]
  cases xs with
  | nil => simp [List.isEmpty]
  | cons x xs =>
    cases possibilities v (x::xs) with
    | nil => simp [List.isEmpty]
    | cons a ys =>
      simp only [List.isEmpty,Bool.false_eq_true,if_false]
      have h : ∃ k, k ∈ a::ys := ⟨a,List.mem_cons_self _ _⟩
      simp only [h,not_true_eq_false,and_false,iff_false]
      split <;> decide

def quantities (pact statute : Bool) : List Rule :=
  (if pact then [⟨.term,10⟩] else []) ++
  (if statute then [⟨.law,12⟩] else []) ++ [⟨.custom,8⟩]

theorem different_orders (pact statute : Bool) (n : Nat) :
    response .alternative (quantities pact statute) n = .conflict ↔
      pact = true ∧ statute = true := by
  rw [clash_iff]
  simp only [← possible_iff]
  cases pact <;> cases statute <;> simp [possibilities,quantities,program,
    cumulative,Source.primary,List.all,List.any] <;> decide

def contrast := [Rule.mk .custom 8,Rule.mk .ordinary 9]

theorem two_readings :
    response .alternative contrast 8 = .yes ∧ response .alternative contrast 9 = .yes ∧
    response .together contrast 8 = .conflict ∧
    response .together [⟨.custom,8⟩,⟨.ordinary,8⟩] 8 = .yes ∧
    response .together (⟨.term,10⟩::contrast) 8 = .no ∧
    response .alternative (⟨.term,10⟩::contrast) 10 = .yes ∧
    response .alternative [] 8 = .unknown := by decide


structure Places where
  contract : Option Nat
  statute : Option Nat
  regulation : Option Nat
  practice : Option Nat
  nature : Option Nat
  deriving DecidableEq, Repr

def Places.addresses (p : Places) :=
  [p.contract,p.statute,p.regulation,p.practice,p.nature].bind Option.toList

def Gap (p : Places) := p.contract = none ∧ p.statute = none ∧
  p.regulation = none ∧ p.practice = none ∧ p.nature = none

theorem empty_places (p : Places) : p.addresses = [] ↔ Gap p := by
  obtain ⟨a,b,c,d,e⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [Places.addresses,
    List.bind,Option.toList,Gap]

def cash (p : Places) (home : Nat) :=
  if p.addresses.isEmpty then [home] else p.addresses

theorem address_iff (p : Places) (home addr : Nat) :
    addr ∈ cash p home ↔ (Gap p ∧ addr = home) ∨ addr ∈ p.addresses := by
  rw [← empty_places]
  unfold cash
  cases p.addresses <;> simp [List.isEmpty]

def nowhere : Places := ⟨none,none,none,none,none⟩

theorem loan :
    7 ∈ cash nowhere 7 ∧ 8 ∉ cash nowhere 7 ∧
    8 ∈ cash {nowhere with practice:=some 8} 7 ∧
    7 ∉ cash {nowhere with practice:=some 8} 7 ∧
    8 ∈ cash nowhere 8 := by decide

end Dogma.Standard
