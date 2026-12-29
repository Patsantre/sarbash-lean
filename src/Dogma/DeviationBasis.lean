import Dogma.ExchangeExceptions
import Dogma.ExchangeAccount




set_option autoImplicit false
namespace Dogma.Exchange.DeviationBasis

structure Point where
  version : Key
  turn : Key
  order : Batch.Order
  seen : Batch.Entries
  cut : Moment
  reciprocal : Bool
  deriving Repr, DecidableEq

def Point.pairing (p : Point) : Pair := {p.order.link with interlocked := p.reciprocal}

inductive Source where | statute | contract
  deriving Repr, DecidableEq

inductive Head where
  | measure (r : Remedy)
  | loss
  | court (side : Batch.Side)
  deriving Repr, DecidableEq

inductive Scope where
  | second | third | only (head : Head)
  deriving Repr, DecidableEq

def covers : Scope → Head → Bool
  | .only x, y => x == y
  | .second, .measure _ | .second, .loss | .third, .court _ => true
  | _, _ => false


inductive Scale where | capAt (n : Nat) | replace (n : Nat)
  deriving Repr, DecidableEq


inductive Link where
  | exclude | attach (how : Attachment)

  | suspensionOnly
  deriving Repr, DecidableEq

inductive Barrier where | retain | lift
  deriving Repr, DecidableEq



inductive Clause where
  | second (refusal suspension : Scale) (loss : Link)
  | third (seller buyer : Barrier)
  | measure (r : Remedy) (value : Scale)
  | loss (value : Link)
  | court (side : Batch.Side) (value : Barrier)
  deriving Repr, DecidableEq

structure Question (α : Type) where
  head : Head
  extract : Clause → Option α

def measure (r : Remedy) : Question Scale :=
  ⟨.measure r, fun
    | .second x y _ => some (if r = .abandon then x else y)
    | .measure s x => if r = s then some x else none
    | _ => none⟩

def loss : Question Link :=
  ⟨.loss, fun
    | .second _ _ x | .loss x => some x
    | _ => none⟩

def court (s : Batch.Side) : Question Barrier :=
  ⟨.court s, fun
    | .third x y => some (if s = .seller then x else y)
    | .court t x => if s = t then some x else none
    | _ => none⟩

theorem paragraphTwo (x y z s) :
    (measure .abandon).extract (.second x y z) = some x ∧
    (measure .suspend).extract (.second x y z) = some y ∧
    loss.extract (.second x y z) = some z ∧
    (court s).extract (.second x y z) = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem paragraphThree (x y r) :
    (court .seller).extract (.third x y) = some x ∧
    (court .buyer).extract (.third x y) = some y ∧
    (measure r).extract (.third x y) = none ∧ loss.extract (.third x y) = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

inductive Entry where
  | complete (scope : Scope)
  | term (clause : Clause)
  deriving Repr, DecidableEq

structure Row where
  point : Point
  source : Source
  doc : Key
  entry : Entry
  deriving Repr, DecidableEq

abbrev Register := List Row

variable {α : Type}

def select (p : Point) (s : Source) (rs : Register) :=
  rs.filter (fun r => r.point == p && r.source == s)

theorem select_iff (p s rs r) :
    r ∈ select p s rs ↔ r ∈ rs ∧ r.point = p ∧ r.source = s := by
  simp [select,List.mem_filter]

def closed (p : Point) (s : Source) (rs : Register) (q : Question α) :=
  (select p s rs).any fun r => match r.entry with
    | .complete a => covers a q.head
    | _ => false

def terms (p : Point) (s : Source) (rs : Register) (q : Question α) :=
  (select p s rs).filterMap fun r => match r.entry with
    | .term c => q.extract c
    | _ => none

def Complete (p : Point) (s : Source) (rs : Register) (q : Question α) :=
  ∃ d a, Row.mk p s d (.complete a) ∈ rs ∧ covers a q.head = true

def States (p : Point) (s : Source) (rs : Register) (q : Question α) (x : α) :=
  ∃ d c, Row.mk p s d (.term c) ∈ rs ∧ q.extract c = some x

theorem closed_iff (p s rs) (q : Question α) :
    closed p s rs q = true ↔ Complete p s rs q := by
  simp only [closed,List.any_eq_true,select_iff,Complete]
  constructor
  · rintro ⟨⟨_,_,d,a⟩,⟨i,rfl,rfl⟩,h⟩
    cases a with
    | complete a => exact ⟨d,a,i,h⟩
    | term _ => contradiction
  · rintro ⟨d,a,i,h⟩
    exact ⟨⟨p,s,d,.complete a⟩,⟨i,rfl,rfl⟩,h⟩

private theorem filtered {β : Type} (f : β → Option α) (ys : List β) (x : α) :
    x ∈ ys.filterMap f ↔ ∃ y ∈ ys, f y = some x := by
  induction ys with
  | nil => simp [List.filterMap]
  | cons a ys ih =>
    rw [show (∃ y ∈ a::ys, f y = some x) ↔ f a = some x ∨ ∃ y ∈ ys, f y = some x by
      constructor
      · rintro ⟨y,i,h⟩
        rcases List.mem_cons.mp i with rfl|j
        · exact .inl h
        · exact .inr ⟨y,j,h⟩
      · rintro (h|⟨y,j,h⟩)
        · exact ⟨a,List.mem_cons_self ..,h⟩
        · exact ⟨y,List.mem_cons_of_mem _ j,h⟩]
    cases h : f a <;> simp [List.filterMap,h,ih,eq_comm]

theorem terms_iff (p s rs) (q : Question α) (x : α) :
    x ∈ terms p s rs q ↔ States p s rs q x := by
  simp only [terms,filtered,select_iff,States]
  constructor
  · rintro ⟨⟨_,_,d,a⟩,⟨i,rfl,rfl⟩,h⟩
    cases a with
    | term c => exact ⟨d,c,i,h⟩
    | complete _ => contradiction
  · rintro ⟨d,c,i,h⟩
    exact ⟨⟨p,s,d,.term c⟩,⟨i,rfl,rfl⟩,h⟩

inductive Finding (α : Type) where
  | gap | absent | conflict | found (value : α)
  deriving Repr, DecidableEq




def collect [DecidableEq α] (done : Bool) : List α → Finding α
  | [] => if done then .absent else .gap
  | x::xs => if xs.all (· == x) then .found x else .conflict

def inspect [DecidableEq α] (p : Point) (s : Source) (rs : Register) (q : Question α) :=
  collect (closed p s rs q) (terms p s rs q)

def ReadingOf (p : Point) (s : Source) (rs : Register) (q : Question α) :
    Finding α → Prop
  | .gap => ¬ Complete p s rs q ∧ ¬ ∃ x, States p s rs q x
  | .absent => Complete p s rs q ∧ ¬ ∃ x, States p s rs q x
  | .found x => States p s rs q x ∧ ∀ y, States p s rs q y → y = x
  | .conflict => ∃ x y, States p s rs q x ∧ States p s rs q y ∧ x ≠ y

private theorem disagreement [DecidableEq α] (x : α) (xs : List α) :
    (¬ ∀ y ∈ xs, y = x) ↔ ∃ a b, a ∈ x::xs ∧ b ∈ x::xs ∧ a ≠ b := by
  constructor
  · intro h
    by_cases w : ∃ y ∈ xs, y ≠ x
    · obtain ⟨y,i,n⟩ := w
      exact ⟨y,x,List.mem_cons_of_mem _ i,List.mem_cons_self ..,n⟩
    · exact False.elim (h (fun y i => by
        by_cases e : y = x
        · exact e
        · exact False.elim (w ⟨y,i,e⟩)))
  · rintro ⟨a,b,i,j,n⟩ h
    have all : ∀ z ∈ x::xs, z = x := fun z k => (List.mem_cons.mp k).elim id (h z)
    exact n ((all a i).trans (all b j).symm)

theorem inspect_iff [DecidableEq α] (p s rs) (q : Question α) (f : Finding α) :
    inspect p s rs q = f ↔ ReadingOf p s rs q f := by
  unfold inspect
  cases f <;> simp only [ReadingOf,← closed_iff,← terms_iff]
  · cases terms p s rs q with
    | nil => cases closed p s rs q <;> simp [collect]
    | cons x xs =>
      have e : ∃ a, a ∈ x::xs := ⟨x,List.mem_cons_self ..⟩
      simp only [e,not_true,and_false,collect]
      split <;> simp
  · cases terms p s rs q with
    | nil => cases closed p s rs q <;> simp [collect]
    | cons x xs =>
      have e : ∃ a, a ∈ x::xs := ⟨x,List.mem_cons_self ..⟩
      simp only [e,not_true,and_false,collect]
      split <;> simp
  · cases terms p s rs q with
    | nil => cases closed p s rs q <;> simp [collect]
    | cons x xs =>
      rw [← disagreement]
      simp only [collect,List.all_eq_true,beq_iff_eq]
      split <;> simp_all <;> assumption
  · rename_i z
    cases terms p s rs q with
    | nil => cases closed p s rs q <;> simp [collect]
    | cons x xs =>
      simp only [collect,List.all_eq_true,beq_iff_eq]
      constructor
      · intro h
        split at h
        · next k =>
          cases h
          exact ⟨List.mem_cons_self ..,fun y i => (List.mem_cons.mp i).elim id (k y)⟩
        · contradiction
      · rintro ⟨_,all⟩
        have e := all x (List.mem_cons_self ..)
        subst z
        rw [if_pos (fun y i => all y (List.mem_cons_of_mem _ i))]

theorem otherPoint [DecidableEq α] (p s rs) (q : Question α) (r : Row)
    (h : r.point ≠ p ∨ r.source ≠ s) :
    inspect p s (r::rs) q = inspect p s rs q := by
  rcases h with h|h <;> simp [inspect,closed,terms,select,h]


theorem sameRows [DecidableEq α] (p s rs ts) (q : Question α)
    (same : ∀ r : Row, r ∈ rs ↔ r ∈ ts) :
    inspect p s rs q = inspect p s ts q := by
  apply (inspect_iff ..).mpr
  have spec : ReadingOf p s ts q (inspect p s ts q) := (inspect_iff ..).mp rfl
  cases k : inspect p s ts q <;> rw [k] at spec <;>
    simpa only [ReadingOf,Complete,States,same] using spec

theorem otherConsequence [DecidableEq α] (p s rs) (q : Question α) (d c)
    (outside : q.extract c = none) :
    inspect p s (⟨p,s,d,.term c⟩ :: rs) q = inspect p s rs q := by
  simp [inspect,closed,terms,select,List.filterMap,outside]

end Dogma.Exchange.DeviationBasis
