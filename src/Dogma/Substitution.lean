import Dogma.OptionalTerms



set_option autoImplicit false
namespace Dogma.Optional
open Alternative

structure Address where
  debt : Key
  actor : Person
  to : Person
  act : Act
  responseTo : Option Key := none
  deriving Repr, DecidableEq
abbrev Step := Item Address

def matchesStep (a : Case) (act : Act) (t : Moment) (p q : Person) (e : Step) :=
  e.deal == a.deal && e.what.debt == a.debt && e.what.actor == p && e.what.to == q &&
    e.what.act == act && e.time.inside a.fromTime t

def At (a : Case) (act : Act) (t : Moment) (p q : Person) (e : Step) :=
  e.deal = a.deal ∧ e.what.debt = a.debt ∧ e.what.actor = p ∧ e.what.to = q ∧
    e.what.act = act ∧ a.fromTime.through e.time = true ∧ e.time.through t = true

theorem at_iff (a : Case) (act : Act) (t : Moment) (p q : Person) (e : Step) :
    matchesStep a act t p q e = true ↔ At a act t p q e := by
  simp [matchesStep,At,Moment.inside,and_assoc]

structure Tender where
  start : Step
  offer : Item Delivery
  sound : Bool
  acceptance : Option Step
  deriving Repr, DecidableEq

def correct (a : Case) (z : Pair) (t : Moment) (b : Tender) :=
  fits a z && matchesStep a z.backup t a.d a.k b.start &&
    b.start.uid != b.offer.uid && b.offer.time.inside b.start.time t &&
    b.sound && (owes a z.backup).direct b.offer && b.offer.what.units == z.backup.units

def Corresponds (a : Case) (z : Pair) (t : Moment) (b : Tender) :=
  Structure a z ∧ At a z.backup t a.d a.k b.start ∧ b.start.uid ≠ b.offer.uid ∧
    b.start.time.through b.offer.time = true ∧ b.offer.time.through t = true ∧
    b.sound = true ∧ Qualifies (owes a z.backup) b.offer ∧ b.offer.what.units = z.backup.units

theorem correct_iff (a : Case) (z : Pair) (t : Moment) (b : Tender) :
    correct a z t b = true ↔ Corresponds a z t b := by
  simp [correct,Corresponds,fits_iff,at_iff,Moment.inside,direct_iff,and_assoc]

def took (a : Case) (z : Pair) (t : Moment) (b : Tender) :=
  b.acceptance.any fun e => matchesStep a z.backup t a.k a.d e &&
    e.what.responseTo == some b.offer.uid && b.offer.time.through e.time && e.uid != b.offer.uid && e.uid != b.start.uid

def Accepted (a : Case) (z : Pair) (t : Moment) (b : Tender) :=
  ∃ e, b.acceptance = some e ∧ At a z.backup t a.k a.d e ∧
    e.what.responseTo = some b.offer.uid ∧ b.offer.time.through e.time = true ∧ e.uid ≠ b.offer.uid ∧ e.uid ≠ b.start.uid

theorem took_iff (a : Case) (z : Pair) (t : Moment) (b : Tender) :
    took a z t b = true ↔ Accepted a z t b := by
  unfold took Accepted
  cases b.acceptance <;> simp [Option.any,at_iff,and_assoc]



def timely (a : Case) (z : Pair) (t : Moment) (b : Tender) :=
  correct a z t b && b.start.time.through a.deadline



def completedOn (a : Case) (z : Pair) (t : Moment) (b : Tender) :=
  timely a z t b && took a z t b

theorem must_accept (a : Case) (z : Pair) (t : Moment) (b : Tender) :
    timely a z t b = true ↔ Corresponds a z t b ∧ b.start.time.through a.deadline = true := by
  simp [timely,correct_iff]

theorem completedOn_iff (a : Case) (z : Pair) (t : Moment) (b : Tender) :
    completedOn a z t b = true ↔ Corresponds a z t b ∧ b.start.time.through a.deadline = true ∧
      Accepted a z t b := by simp [completedOn,must_accept,took_iff,and_assoc]

theorem debtor_alone (a : Case) (z : Pair) (t : Moment) (b : Tender)
    (h : timely a z t b = true) :
    b.start.what.actor = a.d ∧ z.authorized = a.d ∧ b.start.what.actor ≠ a.k := by
  obtain ⟨⟨g,s,_⟩,_⟩ := (must_accept _ _ _ _).mp h
  have e := s.2.2.1
  exact ⟨e,g.2.2.2.1,by rw [e]; exact g.1.1⟩

inductive Scope where
  | unexamined | inconsistent | otherRegime | otherClause | abstention | applicable
  deriving Repr, DecidableEq


def scope (x : Text) (z : Pair) :=
  match classify x with
  | .unexamined => Scope.unexamined
  | .inconsistent => .inconsistent
  | .optional w =>
    if z≠w then .otherClause
    else if w.backup.mode=Mode.abstain then .abstention
    else .applicable
  | _ => .otherRegime

theorem scope_iff (x z) :
    scope x z=.applicable ↔ classify x=.optional z ∧ z.backup.mode=.doAct := by
  unfold scope
  cases classify x <;> simp
  rename_i v
  by_cases h : z=v
  · subst z; cases v.backup.mode <;> simp
  · simp [h,Ne.symm h]

def obliged (x : Text) (z : Pair) (t : Moment) (b : Tender) :=
  if scope x z=.applicable then some (timely x.terms z t b) else none

def complete (x : Text) (z : Pair) (t : Moment) (b : Tender) :=
  if scope x z=.applicable then some (completedOn x.terms z t b) else none

theorem owesReplacement (x z t b) :
    obliged x z t b=some true ↔
      classify x=.optional z ∧ z.backup.mode=.doAct ∧ Corresponds x.terms z t b ∧
      b.start.time.through x.terms.deadline=true := by
  by_cases k : scope x z=.applicable <;>
    simp only [obliged,←and_assoc,←scope_iff]
  · simp [k,must_accept]
  · simp [k]

theorem complete_iff (x z t b) :
    complete x z t b=some true ↔
      obliged x z t b=some true ∧ Accepted x.terms z t b := by
  by_cases k : scope x z=.applicable <;> simp [complete,obliged,k,completedOn,took_iff]

theorem onePair (x z y t s b c) (h : obliged x z t b=some true)
    (g : obliged x y s c=some true) : z=y := by
  have p := ((owesReplacement ..).mp h).1
  have q := ((owesReplacement ..).mp g).1
  exact Regime.optional.inj (p.symm.trans q)

end Dogma.Optional
