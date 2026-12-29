import Dogma.TimeRule
import Dogma.CashObligation
import Dogma.Costs



set_option autoImplicit false
namespace Dogma.Venue

inductive Voice where | quote | explanation
  deriving Repr, DecidableEq
inductive Choice where | all | alternative
  deriving Repr, DecidableEq
inductive Link where | individual (residence : Nat) | company (seat : Nat)
  deriving Repr, DecidableEq
def Link.address : Link → Nat
  | .individual a | .company a => a

structure SourceSet where
  written : Standard.Places := Standard.nowhere
  otherTransaction : Option Nat := none
  deriving Repr, DecidableEq

inductive Office where | bank | branch | unit | representation
  deriving Repr, DecidableEq
structure Service where
  institution : Nat
  office : Office
  site : Nat
  client : Person
  bankAccount : Key
  clientAccount : Key
  chosenBy : Person
  deriving Repr, DecidableEq

def serves (v : Voice) (k : Person) (b : Service) :=
  b.client == k && (if v == Voice.quote then b.office != .representation else b.office != .unit)

theorem serves_iff (v : Voice) (k : Person) (b : Service) :
    serves v k b = true ↔ b.client = k ∧
      ((v = .quote ∧ b.office ≠ .representation) ∨ (v = .explanation ∧ b.office ≠ .unit)) := by
  cases v <;> simp [serves]

inductive SiteType where | production | storage
  deriving Repr, DecidableEq
structure Site where
  kind : SiteType
  place : Nat
  existsFrom : Moment
  knownFrom : Option Moment
  deriving Repr, DecidableEq

def known (presume : Bool) (born : Moment) (s : Site) :=
  s.existsFrom.through born && (presume || s.knownFrom.any (·.through born))

def Known (presume : Bool) (born : Moment) (s : Site) :=
  s.existsFrom.through born = true ∧
    (presume = true ∨ ∃ t, s.knownFrom = some t ∧ t.through born = true)

theorem known_iff (presume : Bool) (born : Moment) (s : Site) :
    known presume born s = true ↔ Known presume born s := by
  cases h : s.knownFrom <;> simp [known,Known,h,Option.any]

inductive Transfer where
  | short (business : Bool) (places : List Site) (receiverTransports : Bool)
  | carriage (firstCarrier : Option Nat) (laterCarriers : List Nat)
  | deliver (destination : Nat)
  deriving Repr, DecidableEq

inductive Category where
  | immovable (site : Nat) (document : Nat)
  | goods (arrangement : Transfer)
  | cash
  | bank (offices : List Service) (exceptionByLaw : Option Nat)
  | residual
  deriving Repr, DecidableEq

structure Case where
  claim : Bond
  born : Moment
  debtorHome : Link
  creditorHomeAtBirth : Link
  pointers : SourceSet
  category : Category
  deriving Repr, DecidableEq

def isKind (c : Case) :=
  match c.category, c.claim.object with
  | .cash, _ | .bank .., _ => Foreign.cashBond c.claim
  | .immovable .., .thing _ | .goods .., .thing _ => c.claim.conduct == Dogma.Mode.doAct
  | .residual, .money _ | .residual, .thing _ => c.claim.conduct == Dogma.Mode.abstain
  | .residual, _ => true
  | _, _ => false

theorem cash_iff (c : Case) (cat : c.category = .cash ∨ ∃ os k, c.category = .bank os k) :
    isKind c = true ↔ c.claim.conduct = .doAct ∧ ∃ k, c.claim.object = .money k := by
  rcases cat with h | ⟨os,k,h⟩ <;> simp [isKind,h,Foreign.cashBond_iff]

def specific (v : Voice) (c : Case) :=
  c.pointers.written.addresses ++
    (if v == Voice.explanation then c.pointers.otherTransaction.toList else []) ++
    (match c.category with
    | .goods (.deliver a) => [a]
    | .bank _ s => s.toList
    | _ => [])

def Contains (v : Voice) (c : Case) (a : Nat) :=
  a ∈ c.pointers.written.addresses ∨
  (v = .explanation ∧ c.pointers.otherTransaction = some a) ∨
  c.category = .goods (.deliver a) ∨
  ∃ os, c.category = .bank os (some a)

theorem in_option {α : Type} (s : Option α) (a : α) :
    a ∈ s.toList ↔ s = some a := by cases s <;> simp [Option.toList] <;> exact eq_comm

theorem specific_iff (v : Voice) (c : Case) (a : Nat) :
    a ∈ specific v c ↔ Contains v c a := by
  have u : a ∈ (if v == Voice.explanation then c.pointers.otherTransaction.toList else []) ↔
      v = .explanation ∧ c.pointers.otherTransaction = some a := by
    cases v <;> simp [in_option]
  simp only [specific,Joint.append,u,Contains,or_assoc]
  cases h : c.category <;> simp [in_option]
  next t => cases t <;> simp [eq_comm]

def knownSites (presume : Bool) (born : Moment) (xs : List Site) :=
  (xs.filter (known presume born)).map Site.place

theorem knownSites_iff (p : Bool) (born : Moment) (xs : List Site) (a : Nat) :
    a ∈ knownSites p born xs ↔ ∃ s ∈ xs, Known p born s ∧ s.place = a := by
  simp [knownSites,List.mem_map,List.mem_filter,known_iff,and_assoc]

def fallback (v : Voice) (presume : Bool) (c : Case) : List Nat :=
  let d := c.debtorHome.address
  match c.category with
  | .immovable site _ => [site]
  | .goods (.deliver a) => [a]
  | .goods (.carriage first _) => first.toList
  | .goods (.short pro xs _) =>
    let places := knownSites presume c.born xs
    if pro && !places.isEmpty then places else [d]
  | .cash => [c.creditorHomeAtBirth.address]
  | .bank os _ => (os.filter (serves v c.claim.creditor)).map Service.site
  | .residual => [d]

def alternatives (v : Voice) (p : Bool) (c : Case) :=
  if isKind c then
    let xs := specific v c
    if xs.isEmpty then fallback v p c else xs
  else []

def answers (v : Voice) (m : Choice) (p : Bool) (c : Case) :=
  let xs := alternatives v p c
  xs.filter fun a => m == .alternative || (specific v c).all (· == a)

def Route (v : Voice) (p : Bool) (c : Case) (a : Nat) :=
  isKind c = true ∧ (Contains v c a ∨ ((¬∃ d, Contains v c d) ∧ a ∈ fallback v p c))

def Legal (v : Voice) (m : Choice) (p : Bool) (c : Case) (a : Nat) :=
  Route v p c a ∧ (m = .all → ∀ b, Contains v c b → b = a)

theorem empty {α : Type} (ys : List α) : ys.isEmpty = true ↔ ¬∃ y, y ∈ ys := by
  cases ys with
  | nil => simp [List.isEmpty]
  | cons y ys =>
    exact ⟨(fun h => by cases h),fun f => False.elim (f ⟨y,List.mem_cons_self _ _⟩)⟩

theorem routes_iff (v : Voice) (p : Bool) (c : Case) (a : Nat) :
    a ∈ alternatives v p c ↔ Route v p c a := by
  simp only [alternatives,Route,← specific_iff,empty]
  cases isKind c <;> simp
  by_cases u : ∀ b, b ∉ specific v c
  · simp [u,empty]
  · simp [u,empty]

theorem answers_iff (v : Voice) (m : Choice) (p : Bool) (c : Case) (a : Nat) :
    a ∈ answers v m p c ↔ Legal v m p c a := by
  cases m <;> simp [answers,Legal,List.mem_filter,List.all_eq_true,routes_iff,specific_iff]

theorem cashAt (v m p) (c : Case) (n) (cat : c.category = .cash ∨ ∃ os k, c.category = .bank os k)
    (ok : n ∈ answers v m p c) : Foreign.cashBond c.claim = true := by
  rw [Foreign.cashBond_iff,← cash_iff c cat]
  exact ((answers_iff ..).mp ok).1.1

theorem no_arbitrary (v : Voice) (p : Bool) (c : Case) (a b : Nat)
    (ha : Contains v c a) (hb : Contains v c b) (ne : a ≠ b) :
    ¬∃ n, n ∈ answers v .all p c := by
  rintro ⟨n,h⟩
  have u := ((answers_iff _ _ _ _ _).mp h).2 rfl
  exact ne ((u a ha).trans (u b hb).symm)

def inquire (v : Voice) (m : Choice) (p : Bool) (options : List Case) :=
  options.bind (answers v m p)

theorem inquire_iff (v : Voice) (m : Choice) (p : Bool) (options : List Case) (a : Nat) :
    a ∈ inquire v m p options ↔ ∃ c ∈ options, Legal v m p c a := by
  simp only [inquire,Joint.collect,answers_iff]

end Dogma.Venue
