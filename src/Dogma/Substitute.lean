import Dogma.EndEvents



set_option autoImplicit false
namespace Dogma.Substitute

inductive Purpose where | ordinary | immediate | substitute
  deriving Repr, DecidableEq

structure Terms where
  key : Key
  debt : Key
  d : Person
  k : Person
  atTime : Moment
  both : Bool
  intent : Purpose
  asset : Object
  count : Nat
  title : Bool
  deriving Repr, DecidableEq

structure Title where
  agreement : Key
  subject : Object
  owner : Person
  whenAt : Moment
  deriving Repr, DecidableEq

structure Episode where
  terms : Terms
  forAgreement : Key
  sending : Item Delivery
  reached : Bool
  entry : Option Title
  deriving Repr, DecidableEq

def eligible : Object → Bool := Priority.inKind

theorem eligible_iff (o : Object) :
    eligible o = true ↔ (∃ i, o = .thing i) ∨ ∃ j, o = .money j := by
  exact Priority.inKind_iff o

def assent (b : Bond) (t : Terms) (cut : Moment) :=
  t.both && t.debt == b.key && t.d == b.debtor && t.k == b.creditor &&
    t.d != t.k && t.atTime.through cut && decide (0 < b.units)

def Mutual (b : Bond) (t : Terms) (cut : Moment) :=
  t.both = true ∧ t.debt = b.key ∧ t.d = b.debtor ∧ t.k = b.creditor ∧
    t.d ≠ t.k ∧ t.atTime.through cut = true ∧ 0 < b.units

theorem mutual_iff (b : Bond) (t : Terms) (cut : Moment) :
    assent b t cut = true ↔ Mutual b t cut := by simp [assent,Mutual,and_assoc]

def title (x : Episode) (cut : Moment) :=
  !x.terms.title || x.entry.any fun e => e.agreement == x.terms.key &&
    e.subject == x.terms.asset && e.owner == x.terms.k &&
      e.whenAt.inside x.terms.atTime cut

def Vested (x : Episode) (cut : Moment) :=
  x.terms.title = true → ∃ e, x.entry = some e ∧ e.agreement = x.terms.key ∧
    e.subject = x.terms.asset ∧ e.owner = x.terms.k ∧
      x.terms.atTime.through e.whenAt = true ∧ e.whenAt.through cut = true

theorem title_iff (x : Episode) (cut : Moment) :
    title x cut = true ↔ Vested x cut := by
  unfold title Vested
  cases x.entry <;> cases x.terms.title <;> simp [Option.any,and_assoc,Moment.inside]

def given (b : Bond) (x : Episode) (cut : Moment) :=
  let e := x.sending
  let t := x.terms
  x.reached && x.forAgreement == t.key && e.deal == b.deal && e.what.forKey == b.key &&
    e.what.giver == b.debtor && e.what.recipient == b.creditor &&
    eligible t.asset && e.what.object == t.asset && decide (0 < t.count) &&
    e.what.units == t.count && e.time.inside t.atTime cut && title x cut

def Given (b : Bond) (x : Episode) (cut : Moment) :=
  x.reached = true ∧ x.forAgreement = x.terms.key ∧ x.sending.deal = b.deal ∧ x.sending.what.forKey = b.key ∧
    x.sending.what.giver = b.debtor ∧ x.sending.what.recipient = b.creditor ∧
    ((∃ i, x.terms.asset = .thing i) ∨ ∃ j, x.terms.asset = .money j) ∧
    x.sending.what.object = x.terms.asset ∧ 0 < x.terms.count ∧
    x.sending.what.units = x.terms.count ∧ x.terms.atTime.through x.sending.time = true ∧
    x.sending.time.through cut = true ∧ Vested x cut

theorem given_iff (b : Bond) (x : Episode) (cut : Moment) :
    given b x cut = true ↔ Given b x cut := by
  simp [given,Given,eligible_iff,Moment.inside,title_iff,and_assoc]

def ends (b : Bond) (x : Episode) (cut : Moment) :=
  assent b x.terms cut &&
  (x.terms.intent == .immediate || (x.terms.intent == .substitute && given b x cut))

def End (b : Bond) (x : Episode) (cut : Moment) :=
  Mutual b x.terms cut ∧ (x.terms.intent = .immediate ∨
    x.terms.intent = .substitute ∧ Given b x cut)

theorem ends_iff (b : Bond) (x : Episode) (cut : Moment) :
    ends b x cut = true ↔ End b x cut := by simp [ends,End,mutual_iff,given_iff]

theorem by_substitute (b : Bond) (x : Episode) (cut : Moment)
    (h : x.terms.intent = .substitute) :
    ends b x cut = true ↔ Mutual b x.terms cut ∧ Given b x cut := by
  simp [ends_iff,End,h]

theorem indispensable (b : Bond) (x : Episode) (cut : Moment)
    (h : x.terms.intent = .substitute) (g : x.reached = false) :
    ends b x cut = false := by simp [ends,given,h,g]

def ledger (xs : List Bond) (x : Episode) (cut : Moment) :=
  xs.filter fun b => !(ends b x cut)

theorem remaining (xs : List Bond) (x : Episode) (cut : Moment) (b : Bond) :
    b ∈ ledger xs x cut ↔ b ∈ xs ∧ ¬ End b x cut := by
  simp [ledger,List.mem_filter,← ends_iff]

theorem no_new (xs : List Bond) (x : Episode) (cut : Moment) (b : Bond)
    (h : b ∈ ledger xs x cut) : b ∈ xs := ((remaining _ _ _ _).mp h).1

theorem other (xs : List Bond) (x : Episode) (cut : Moment) (b : Bond)
    (h : x.terms.debt ≠ b.key) : b ∈ ledger xs x cut ↔ b ∈ xs := by
  simp [remaining,End,Mutual,h]

def balanceAt (b : Bond) (x : Episode) (cut : Moment) :=
  if x.terms.intent == .ordinary && x.reached then (balance b cut [x.sending]).openAmount
  else if ends b x cut then 0 else b.units

theorem balance_iff (b : Bond) (x : Episode) (cut : Moment)
    (h : x.terms.intent = .substitute) (p : 0 < b.units) :
    balanceAt b x cut = 0 ↔ Mutual b x.terms cut ∧ Given b x cut := by
  simp only [balanceAt,← by_substitute b x cut h]
  simp [h,Nat.ne_of_gt p]

end Dogma.Substitute
