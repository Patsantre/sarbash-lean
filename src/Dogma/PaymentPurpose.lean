import Dogma.PrincipalReceipt
import Dogma.OptionalMenu




set_option autoImplicit false
namespace Dogma.Optional.Purpose
open Alternative

structure Notice where
  key : Key
  actor : Person
  to : Person
  named : Option Act
  deriving Repr, DecidableEq

structure Record where
  step : Item Notice
  paid : Item Delivery
  sound : Bool
  answer : Step
  deriving Repr, DecidableEq


def tender (m : Record) (a : Act) : Tender :=
  ⟨⟨m.step.uid,m.step.deal,m.step.time,⟨m.step.what.key,m.step.what.actor,m.step.what.to,a,none⟩⟩,
    m.paid,m.sound,some m.answer⟩
def tape (b : Tender) : Time.History := {Time.blank with tender:=some b}
def admits (m : Record) (a : Act) := m.step.what.named.all (· == a)

def main (x : Text) (z : Pair) (t : Moment) (m : Record) :=
  let b := tender m z.principal
  scope x z == .applicable && admits m z.principal &&
  matchesStep x.terms z.principal x.terms.deadline x.terms.d x.terms.k b.start &&
  b.start.uid != b.offer.uid && b.start.time.through b.offer.time && b.sound &&
  decide (b.offer.what.units≤z.principal.units) &&
  Time.principalReceipt x.terms z t (tape b)
def substitute (x : Text) (z : Pair) (t : Moment) (m : Record) :=
  admits m z.backup && complete x z t (tender m z.backup)==some true

inductive Outcome where
  | rest (principal : Nat)
  | replaced
  deriving Repr, DecidableEq

def answers (x : Text) (z : Pair) (t : Moment) (m : Record) : List Outcome :=
  (if main x z t m then [Outcome.rest (z.principal.units-m.paid.what.units)] else []) ++
  (if substitute x z t m then [.replaced] else [])

theorem sameNotice (m : Record) (i : Act) : admits m i=true ↔
    ∀ n, m.step.what.named=some n → n=i := by
  cases h : m.step.what.named <;> simp [admits,h,Option.all]

theorem ordinary (x z t m n) :
    Outcome.rest n ∈ answers x z t m ↔
      let b := tender m z.principal
      scope x z=.applicable ∧ (∀ a, m.step.what.named=some a → a=z.principal) ∧
      At x.terms z.principal x.terms.deadline x.terms.d x.terms.k b.start ∧
      m.step.uid≠m.paid.uid ∧ m.step.time.through m.paid.time=true ∧ m.sound=true ∧
      m.paid.what.units≤z.principal.units ∧ Time.ReceivedMain x.terms z t (tape b) ∧
      n=z.principal.units-m.paid.what.units := by
  have a : Outcome.rest n ∈ answers x z t m ↔ main x z t m=true ∧
      n=z.principal.units-m.paid.what.units := by
    cases u : main x z t m <;> cases v : substitute x z t m <;> simp [answers,u,v]
  simp only [a,main,Bool.and_eq_true,beq_iff_eq,sameNotice,at_iff,bne_iff_ne,
    decide_eq_true_eq,Time.principal_iff,and_assoc]
  rfl

theorem backup (x z t m) :
    Outcome.replaced ∈ answers x z t m ↔
      (∀ a, m.step.what.named=some a → a=z.backup) ∧
      (obliged x z t (tender m z.backup)=some true ∧ Accepted x.terms z t (tender m z.backup)) := by
  have a : Outcome.replaced ∈ answers x z t m ↔ substitute x z t m=true := by
    cases u : main x z t m <;> cases v : substitute x z t m <;> simp [answers,u,v]
  simp [a,substitute,sameNotice,complete_iff]

theorem ambiguity (x z t m n) (a : Outcome.rest n ∈ answers x z t m)
    (b : Outcome.replaced ∈ answers x z t m) : m.step.what.named=none := by
  obtain ⟨s,f,_⟩ := (ordinary ..).mp a
  obtain ⟨g,_⟩ := (backup ..).mp b
  have distinct := ((optional_iff ..).mp ((scope_iff ..).mp s).1).2.2.2.2.2.1
  cases h : m.step.what.named with
  | none => rfl
  | some i => exact False.elim (distinct ((f i h).symm.trans (g i h)))

theorem noMainAgain (x z t m n r) (a : Outcome.rest n ∈ answers x z t m) :
    decision r x z t (tape (tender m z.principal)) ≠ some .demand ∧
      m.paid.what.units+n=z.principal.units := by
  obtain ⟨_,_,_,_,_,_,size,k,h⟩ := (ordinary ..).mp a
  exact ⟨omitPaid _ _ _ _ _ k,by omega⟩

theorem noBackupAgain (x z t m r) (a : Outcome.replaced ∈ answers x z t m) :
    decision r x z t (tape (tender m z.backup)) ≠ some .demand :=
  noReturn _ _ _ _ _ (tender m z.backup) rfl ((complete_iff ..).mpr ((backup ..).mp a).2)

end Dogma.Optional.Purpose
