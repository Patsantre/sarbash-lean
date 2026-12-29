import Dogma.PlaceRules




set_option autoImplicit false
namespace Dogma.Venue.Carriage

structure Terms where
  claim : Bond
  born : Moment
  debtorHome : Link
  creditorHome : Link
  pointers : SourceSet
  deriving DecidableEq, Repr

structure Leg where
  debt : Key
  debtor : Person
  object : Object
  destination : Person
  transporter : Person
  site : Nat
  deriving DecidableEq, Repr

abbrev Log := List (Item Leg)

def belongs (t : Terms) (e : Item Leg) :=
  e.deal == t.claim.deal && e.what.debt == t.claim.key &&
  e.what.debtor == t.claim.debtor && e.what.object == t.claim.object &&
  e.what.destination == t.claim.creditor && t.born.through e.time

def Linked (t : Terms) (e : Item Leg) :=
  e.deal = t.claim.deal ∧ e.what.debt = t.claim.key ∧ e.what.debtor = t.claim.debtor ∧
  e.what.object = t.claim.object ∧ e.what.destination = t.claim.creditor ∧
  t.born.through e.time = true

theorem belongs_iff (t e) : belongs t e = true ↔ Linked t e := by
  simp [belongs,Linked,and_assoc]

def point (t : Terms) (complete : Bool) (xs : Log) : Option (Item Leg) :=
  if complete && Trace.ordered xs && xs.all (belongs t) then xs.head? else none

def First (t : Terms) (complete : Bool) (xs : Log) (e : Item Leg) :=
  complete = true ∧ Trace.Admissible xs ∧ (∀ x ∈ xs, Linked t x) ∧
    ∃ tail, xs = e :: tail

theorem first_iff (t k xs e) : point t k xs = some e ↔ First t k xs e := by
  cases xs <;> simp [point,First,Trace.ordered_iff,List.all_eq_true,belongs_iff,and_assoc]

theorem earlier (t k xs e) (h : point t k xs = some e) (x : Item Leg)
    (hx : x ∈ xs) (ne : x ≠ e) : e.time.earlier x.time = true := by
  obtain ⟨_,ad,_,tail,rfl⟩ := (first_iff ..).mp h
  cases ad with
  | cons _ _ _ less =>
    exact (Moment.before_iff ..).mpr (less x ((List.mem_cons.mp hx).resolve_left ne)).2


def project (t : Terms) (k : Bool) (xs : Log) : Case :=
  ⟨t.claim,t.born,t.debtorHome,t.creditorHome,t.pointers,
    .goods (.carriage ((point t k xs).map (·.what.site)) (xs.drop 1 |>.map (·.what.site)))⟩

def locate (v : Voice) (m : Choice) (t : Terms) (k : Bool) (xs : Log) :=
  answers v m false (project t k xs)

theorem address_iff (v m t k xs a) :
    a ∈ locate v m t k xs ↔
    isKind (project t k xs) = true ∧
    (Contains v (project t k xs) a ∨
      ((¬∃ d, Contains v (project t k xs) d) ∧
        ∃ e, First t k xs e ∧ e.what.site = a)) ∧
    (m = Choice.all → ∀ b, Contains v (project t k xs) b → b = a) := by
  have u : Statutory v false (project t k xs) a ↔ ∃ e, First t k xs e ∧ e.what.site = a := by
    simp only [Statutory,project,←first_iff]
    cases point t k xs <;> simp
  rw [locate,legal_iff,u]

end Dogma.Venue.Carriage
