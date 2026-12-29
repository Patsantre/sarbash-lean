import Dogma.Knowledge




set_option autoImplicit false
namespace Dogma

abbrev Person := Nat
abbrev Deal := Nat
abbrev Key := Nat

structure Moment where
  day : Nat
  pos : Nat
  deriving DecidableEq, Repr

def Moment.earlier (a b : Moment) : Bool :=
  decide (a.day < b.day) || (a.day == b.day && decide (a.pos < b.pos))

def Moment.through (a b : Moment) : Bool :=
  a == b || a.earlier b

theorem Moment.before_iff (a b : Moment) :
    a.earlier b = true ↔ a.day < b.day ∨ a.day = b.day ∧ a.pos < b.pos := by
  simp [earlier]

theorem Moment.through_iff (a b : Moment) :
    a.through b = true ↔ a.day < b.day ∨ a.day = b.day ∧ a.pos ≤ b.pos := by
  obtain ⟨d,i⟩ := a
  obtain ⟨e,j⟩ := b
  simp [through,before_iff]
  omega

theorem Moment.trans {a b c : Moment}
    (h : a.earlier b = true) (g : b.earlier c = true) : a.earlier c = true := by
  simp only [before_iff] at *
  omega

theorem Moment.total (a b : Moment) :
    a.earlier b = true ∨ a = b ∨ b.earlier a = true := by
  cases a; cases b; simp [before_iff]; omega


def Moment.inside (a left right : Moment) := left.through a && a.through right


structure Item (α : Type) where
  uid : Key
  deal : Deal
  time : Moment
  what : α
  deriving Repr, DecidableEq

namespace Trace
variable {α : Type}

def ordered : List (Item α) → Bool
  | [] => true
  | a :: rest =>
    rest.all (fun b => a.uid != b.uid && a.time.earlier b.time) && ordered rest

inductive Admissible : List (Item α) → Prop
  | nil : Admissible []
  | cons (a : Item α) (rest : List (Item α)) (tail : Admissible rest)
      (sep : ∀ b ∈ rest, a.uid ≠ b.uid ∧
        (a.time.day < b.time.day ∨ a.time.day = b.time.day ∧ a.time.pos < b.time.pos)) :
       Admissible (a :: rest)

theorem ordered_iff (es : List (Item α)) : ordered es = true ↔ Admissible es := by
  induction es with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons e es ih =>
    simp only [ordered,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,Moment.before_iff,ih]
    constructor
    · exact fun ⟨h,k⟩ => .cons e es k h
    · intro h; cases h with | cons _ _ t g => exact ⟨g,t⟩

theorem unique_id {es : List (Item α)} (h : Admissible es)
    {a b : Item α} (ha : a ∈ es) (hb : b ∈ es) (same : a.uid = b.uid) : a = b := by
  induction h with
  | nil => cases ha
  | cons e es _tail sep ih =>
    rcases List.mem_cons.mp ha with rfl|a'
    · rcases List.mem_cons.mp hb with rfl|b'
      · rfl
      · exact False.elim ((sep b b').1 same)
    · rcases List.mem_cons.mp hb with rfl|b'
      · exact False.elim ((sep a a').1 same.symm)
      · exact ih a' b'

def snapshot (es : List (Item α)) (d : Deal) (asOf : Moment) :=
  es.filter fun e => e.deal == d && e.time.through asOf

theorem snapshot_iff (es : List (Item α)) (d : Deal) (asOf : Moment) (e : Item α) :
    e ∈ snapshot es d asOf ↔ e ∈ es ∧ e.deal = d ∧
      (e.time.day < asOf.day ∨ e.time.day = asOf.day ∧ e.time.pos ≤ asOf.pos) := by
  simp [snapshot,List.mem_filter,Moment.through_iff]

theorem ordered_subset {es : List (Item α)} (h : Admissible es)
    (f : Item α → Bool) : Admissible (es.filter f) := by
  induction h with
  | nil => exact .nil
  | cons e es _tail sep ih =>
    simp only [List.filter]
    split
    · exact .cons _ _ ih (fun b hb => sep b (List.mem_filter.mp hb).1)
    · exact ih
end Trace

namespace Joint
variable {α β γ : Type}

theorem append {x : α} {as bs : List α} :
    x ∈ as ++ bs ↔ x ∈ as ∨ x ∈ bs := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem collect {xs : List α} {f : α → List β} {y : β} :
    y ∈ xs.bind f ↔ ∃ x ∈ xs, y ∈ f x := by
  induction xs with
  | nil => simp [List.bind]
  | cons x xs ih =>
    change (y ∈ f x ++ xs.bind f) ↔ _
    simp only [append,ih,List.mem_cons]
    constructor
    · rintro (ht | ⟨a,ha,hh⟩)
      · exact ⟨x,.inl rfl,ht⟩
      · exact ⟨a,.inr ha,hh⟩
    · rintro ⟨a,he,hf⟩
      rcases he with rfl|he
      · exact Or.inl hf
      · exact Or.inr ⟨a,he,hf⟩

def run (xs : List α) (allow : α → Bool) (view : α → β) : List β :=
  (xs.filter allow).map view

theorem run_iff (xs : List α) (allow : α → Bool) (view : α → β) (b : β)
    (ok : α → Prop) (test : ∀ x, allow x = true ↔ ok x) :
    b ∈ run xs allow view ↔ ∃ x ∈ xs, ok x ∧ view x = b := by
  simp only [run,List.mem_map,List.mem_filter,test,and_assoc]


theorem together (xs : List α) (allow : α → Bool) (left : α → β) (right : α → γ)
    (l : β) (r : γ) :
    (l,r) ∈ run xs allow (fun x => (left x, right x)) ↔
    ∃ x ∈ xs, allow x = true ∧ left x = l ∧ right x = r := by
  simp only [run,List.mem_map,List.mem_filter,Prod.mk.injEq,and_assoc]

theorem possible (xs : List α) (allow : α → Bool) (view : α → β) (ask : β → Bool)
    (b : Bool) :
    (Evidence.conclude (run xs allow view) ask).allows b = true ↔
    ∃ x ∈ xs, allow x = true ∧ ask (view x) = b := by
  rw [Evidence.conclude_iff]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact ⟨x,(List.mem_filter.mp hx).1,(List.mem_filter.mp hx).2,he⟩
  · rintro ⟨x,hx,f,h⟩
    exact ⟨view x,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,f⟩,rfl⟩,h⟩

theorem no_world (ask : β → Bool) : Evidence.conclude [] ask = .conflict := rfl
end Joint




inductive Object where
  | thing (item : Nat)
  | work (result : Nat)
  | service (kind : Nat)
  | contribution (venture : Nat)
  | money (currency : Nat)
  | right (key : Key)
  | shop (street kind : Nat)
  | information (topic : Nat)
  | help (goal : Nat)
  | check (risk : Nat)
  | other (id : Nat)
  deriving Repr, DecidableEq

inductive Mode where | doAct | abstain
  deriving Repr, DecidableEq

inductive Ground where
  | agreement | unilateral | injury | enrichment | statute | restitution | corporate
  | assignment | guarantee | recourse | accessory | derived (id : Nat)
  deriving Repr, DecidableEq

structure Bond where
  key : Key
  deal : Deal
  source : Key
  basis : Ground
  debtor : Person
  creditor : Person
  conduct : Mode
  object : Object
  units : Nat
  deriving Repr, DecidableEq

structure Demand where
  byWhom : Person
  against : Person
  conduct : Mode
  object : Object
  quantity : Nat
  deriving Repr, DecidableEq

def Bond.answer (b : Bond) : Demand :=
  ⟨b.creditor,b.debtor,b.conduct,b.object,b.units⟩

def Bond.matches (b : Bond) (x : Demand) : Bool :=
  b.creditor == x.byWhom && b.debtor == x.against &&
  b.conduct == x.conduct && b.object == x.object && b.units == x.quantity

def Owes (b : Bond) (d k : Person) (m : Mode) (o : Object) (n : Nat) : Prop :=
  b.debtor = d ∧ b.creditor = k ∧ b.conduct = m ∧ b.object = o ∧ b.units = n

theorem demand_iff (b : Bond) (x : Demand) :
    b.matches x = true ↔ Owes b x.against x.byWhom x.conduct x.object x.quantity := by
  simp [Bond.matches,Owes,and_assoc,and_left_comm,and_comm]

theorem exact_request (b : Bond) (x : Demand) :
    b.matches x = true ↔ b.answer = x := by
  obtain ⟨p,q,m,o,n⟩ := x
  simp [Bond.matches,Bond.answer,and_assoc]

theorem two_roles (b : Bond) :
    ∃ k d, Owes b d k b.conduct b.object b.units ∧
      b.matches ⟨k,d,b.conduct,b.object,b.units⟩ = true := by
  exact ⟨b.creditor,b.debtor,⟨rfl,rfl,rfl,rfl,rfl⟩,(exact_request _ _).mpr rfl⟩

end Dogma
