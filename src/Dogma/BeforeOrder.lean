import Dogma.PartialDefenceRecord




set_option autoImplicit false
namespace Dogma.Foreign.PartialDefence.Before
open Actor PersonalOffer

inductive Occasion where
  | assignment (order : Order)
  | initiative (who : Person) (forDebt : Bond)
  | danger (holder owner : Person) (forDebt : Bond) (asset pursued : Key)
      (atRisk enforcement : Bool)
  deriving Repr, DecidableEq

abbrev Entry := Item Occasion

structure Letter where
  reader : Person
  about : Entry
  received : Moment
  deriving Repr, DecidableEq

structure Ledger where
  principal : Bond
  third : Person
  cut : Moment
  events : List Entry := []
  received : List Letter := []
  contract : Option (Item Pact) := none
  deriving Repr, DecidableEq

def visible (a : Ledger) := a.events.filter fun e => e.time.through a.cut

def fits (a : Ledger) (e : Entry) :=
  let b := a.principal
  e.deal == b.deal && match e.what with
    | .assignment o => o.giver == b.debtor && o.performer == a.third &&
      o.toWhom == b.creditor && o.debt == b.key && (o.termsRequire || o.agreed)
    | .initiative u d => u == a.third && d == b
    | .danger u v d g r x y =>
      u == a.third && v == b.debtor && d == b && g == r && x && y

def OccasionFor (a : Ledger) (e : Entry) : Prop :=
  let b := a.principal
  e.deal = b.deal ∧ match e.what with
    | .assignment o => o.giver = b.debtor ∧ o.performer = a.third ∧ o.toWhom = b.creditor ∧
      o.debt = b.key ∧ (o.termsRequire = true ∨ o.agreed = true)
    | .initiative u d => u = a.third ∧ d = b
    | .danger u v d g r x y =>
      u = a.third ∧ v = b.debtor ∧ d = b ∧ g = r ∧ x = true ∧ y = true

theorem fits_iff (a e) : fits a e = true ↔ OccasionFor a e := by
  cases h : e.what <;> simp [fits,OccasionFor,h,and_assoc]

def current (a : Ledger) := (visible a).filter (fits a)

def notified (a : Ledger) (e : Entry) :=
  a.received.any fun l =>
    l.reader == a.principal.creditor && l.about == e &&
      e.time.through l.received && l.received.through a.cut

def Informed (a : Ledger) (e : Entry) :=
  e ∈ a.events ∧ e.time.through a.cut = true ∧ OccasionFor a e ∧
    ∃ l ∈ a.received, l.reader = a.principal.creditor ∧ l.about = e ∧
      e.time.through l.received = true ∧ l.received.through a.cut = true

def known (a : Ledger) := (current a).filter (notified a)

theorem knowledge (a e) : e ∈ known a ↔ Informed a e := by
  simp [known,current,visible,Informed,notified,List.mem_filter,List.any_eq_true,
    fits_iff,and_assoc]

def distinct (a : Ledger) (p : Item Pact) (e : Entry) :=
  p.uid != e.uid && match e.what with
    | .assignment o => !fits a e || p.deal != o.internalDeal
    | _ => true

def Separate (a : Ledger) (p : Item Pact) (e : Entry) :=
  p.uid ≠ e.uid ∧ ∀ o, e.what = .assignment o → OccasionFor a e → p.deal ≠ o.internalDeal

theorem distinct_iff (a p e) : distinct a p e = true ↔ Separate a p e := by
  cases g : e.what <;> cases h : fits a e <;>
    simp [distinct,Separate,g,←fits_iff,h]

def supports (a : Ledger) (p : Item Pact) :=
  p.deal != a.principal.deal && p.uid != a.principal.source && p.time.through a.cut &&
    p.what.maker == a.third && p.what.client == a.principal.creditor &&
    p.what.meeting.draft == p.uid && decide (0 < p.what.units) &&
    Origin.introduction (action p) (promise p) && (visible a).all (distinct a p)

def Independent (a : Ledger) (p : Item Pact) :=
  p.deal ≠ a.principal.deal ∧ p.uid ≠ a.principal.source ∧ p.time.through a.cut = true ∧
  p.what.maker = a.third ∧ p.what.client = a.principal.creditor ∧
  p.what.meeting.draft = p.uid ∧ 0 < p.what.units ∧ p.what.maker ≠ p.what.client ∧
  Origin.Agreed p.what.meeting ∧ p.what.maker ∈ p.what.meeting.people ∧
    p.what.client ∈ p.what.meeting.people ∧ ∀ e ∈ visible a, Separate a p e

theorem supports_iff (a p) : supports a p = true ↔ Independent a p := by
  simp only [supports,Independent,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
    decide_eq_true_eq,Origin.intro_iff,Origin.Formation,action,Origin.CanChange,
    promise,List.all_eq_true,distinct_iff,and_assoc,true_and]

theorem created (a p) (h : Independent a p) :
    Origin.applyAction (action p) none (.create (promise p)) =
      some (.established (promise p)) := by
  obtain ⟨_,_,_,_,_,_,n,d,k,m,c,_⟩ := h
  exact (Origin.action_iff ..).mpr ⟨⟨⟨d,k,m,c⟩,rfl⟩,n,rfl⟩

def admissible (a : Ledger) :=
  a.principal.debtor != a.principal.creditor && a.third != a.principal.debtor &&
    a.third != a.principal.creditor && decide (0 < a.principal.units) &&
    Trace.ordered (visible a) && (visible a).all fun e => e.uid != a.principal.source

def Valid (a : Ledger) :=
  a.principal.debtor ≠ a.principal.creditor ∧ a.third ≠ a.principal.debtor ∧
  a.third ≠ a.principal.creditor ∧ 0 < a.principal.units ∧
    Trace.Admissible (visible a) ∧ ∀ e ∈ visible a, e.uid ≠ a.principal.source

theorem admissible_iff (a) : admissible a = true ↔ Valid a := by
  simp [admissible,Valid,Trace.ordered_iff,List.all_eq_true,and_assoc]

end Dogma.Foreign.PartialDefence.Before
