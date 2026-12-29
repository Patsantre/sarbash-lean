import Dogma.Substitution
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Optional.Time
open Alternative

structure History where
  primary : Option Step
  reserve : Option Step
  demand : Option Step
  suit : Option Step
  tender : Option Tender
  deriving Repr, DecidableEq

def startOf (h : History) :=
  match h.tender with | some b => some b.start | none => h.reserve

def identifiers (h : History) :=
  EventKeys.opt h.primary ++ EventKeys.opt (startOf h) ++
    EventKeys.opt h.demand ++ EventKeys.opt h.suit ++
    match h.tender with | none => [] | some b => b.offer.uid :: EventKeys.opt b.acceptance

def compatible (h : History) :=
  h.tender.all (fun b => h.reserve.all (fun s => s==b.start)) &&
    EventKeys.distinct (identifiers h)

def Consistent (h : History) :=
  (∀ b s, h.tender=some b → h.reserve=some s → s=b.start) ∧
    EventKeys.Unique (identifiers h)

theorem compatible_iff (h) : compatible h=true ↔ Consistent h := by
  rw [compatible,Bool.and_eq_true,EventKeys.distinct_iff,Consistent]
  apply and_congr_left'
  cases h.tender <;> cases h.reserve <;> simp [Option.all]

theorem fromTender (h b) (k : h.tender=some b) : startOf h=some b.start := by
  simp [startOf,k]

inductive Rule where | literal | deadline | firstDemand | litigation | observed
  deriving Repr, DecidableEq



def principalBegun (a : Case) (z : Pair) (h : History) :=
  h.primary.any (matchesStep a z.principal a.deadline a.d a.k) ||
    (startOf h).any (matchesStep a z.principal a.deadline a.d a.k)

def PrincipalStart (a : Case) (z : Pair) (h : History) :=
  (∃ s, h.primary = some s ∧ At a z.principal a.deadline a.d a.k s) ∨
  (∃ s, startOf h = some s ∧ At a z.principal a.deadline a.d a.k s)

theorem starts_iff (a z h) : principalBegun a z h = true ↔ PrincipalStart a z h := by
  unfold principalBegun PrincipalStart
  cases h.primary <;> cases startOf h <;> simp [Option.any,at_iff]

def barrier (a : Case) (z : Pair) (t : Moment) (s : Step) (ask : Option Step) :=
  ask.any fun e => matchesStep a z.principal t a.k a.d e &&
    a.deadline.earlier e.time && e.time.through s.time

def Blocks (a : Case) (z : Pair) (t : Moment) (s : Step) (ask : Option Step) :=
  ∃ e, ask = some e ∧ At a z.principal t a.k a.d e ∧
      a.deadline.earlier e.time = true ∧ e.time.through s.time = true

theorem barrier_iff (a : Case) (z : Pair) (t : Moment) (s : Step) (ask : Option Step) :
    barrier a z t s ask = true ↔ Blocks a z t s ask := by
  unfold barrier Blocks
  cases ask <;> simp [Option.any,at_iff,and_assoc]

def usable (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) (s : Step) :=
  matchesStep a z.backup t a.d a.k s &&
  match r with
  | .deadline => s.time.through a.deadline
  | .firstDemand => !barrier a z t s h.demand && !barrier a z t s h.suit
  | .litigation => !barrier a z t s h.suit
  | .literal | .observed => true

def Begun (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) (s : Step) :=
  At a z.backup t a.d a.k s ∧
  (r = .deadline → s.time.through a.deadline = true) ∧
  (r = .firstDemand → ¬ Blocks a z t s h.demand) ∧
  (r = .firstDemand ∨ r = .litigation → ¬ Blocks a z t s h.suit)

theorem usable_iff (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) (s : Step) :
    usable r a z t h s = true ↔ Begun r a z t h s := by
  cases r <;> simp [usable,Begun,at_iff,← barrier_iff]

def commenced (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) :=
  (startOf h).any (usable r a z t h) || h.primary.any (usable r a z t h)

theorem commenced_iff (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) :
    commenced r a z t h = true ↔ ∃ s, (startOf h = some s ∨ h.primary = some s) ∧ Begun r a z t h s := by
  have one (o : Option Step) : o.any (usable r a z t h) = true ↔
      ∃ s, o=some s ∧ Begun r a z t h s := by cases o <;> simp [Option.any,usable_iff]
  rw [commenced,Bool.or_eq_true,one,one]
  constructor
  · rintro (⟨s,k,v⟩|⟨s,k,v⟩)
    · exact ⟨s,.inl k,v⟩
    · exact ⟨s,.inr k,v⟩
  · rintro ⟨s,k|k,v⟩
    · exact .inl ⟨s,k,v⟩
    · exact .inr ⟨s,k,v⟩

def settled (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) :=
  h.tender.any fun b => (startOf h) == some b.start && usable r a z t h b.start &&
    correct a z t b && took a z t b

def Settled (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) :=
  ∃ b, h.tender = some b ∧ (startOf h) = some b.start ∧ Begun r a z t h b.start ∧
    Corresponds a z t b ∧ Accepted a z t b

theorem settled_iff (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) :
    settled r a z t h = true ↔ Settled r a z t h := by
  unfold settled Settled
  cases h.tender <;> simp [Option.any,usable_iff,correct_iff,took_iff,and_assoc]




def asMain (z : Pair) : Pair := ⟨z.backup,z.principal,z.authorized⟩

def inVolume (z : Pair) (n : Nat) : Pair :=
  {asMain z with backup:={z.principal with units:=n}}

def asPaid (z : Pair) (b : Tender) := inVolume z b.offer.what.units

def recorded (a : Case) (z : Pair) (t : Moment) (b : Tender) :=
  (owes a z.principal).direct b.offer && b.offer.time.inside a.fromTime t && (took a (asMain z) t b || took a (asPaid z b) t b)

def principalReceipt (a : Case) (z : Pair) (t : Moment) (h : History) :=
  h.tender.any (recorded a z t)

def ReceivedMain (a : Case) (z : Pair) (t : Moment) (h : History) :=
  ∃ b, h.tender=some b ∧ Qualifies (owes a z.principal) b.offer ∧
    a.fromTime.through b.offer.time=true ∧ b.offer.time.through t=true ∧
    (Accepted a (asMain z) t b ∨ Accepted a (asPaid z b) t b)

theorem principal_iff (a z t h) : principalReceipt a z t h=true ↔ ReceivedMain a z t h := by
  unfold principalReceipt ReceivedMain
  cases h.tender <;> simp [Option.any,recorded,direct_iff,Moment.inside,took_iff,and_assoc]



def discrepancy (a : Case) (z : Pair) (t : Moment) (h : History) :=
  h.tender.any fun b => (owes a z.principal).direct b.offer &&
    b.offer.time.inside a.fromTime t && !recorded a z t b &&
    b.acceptance.any fun e => took a (inVolume z e.what.act.units) t b

def claim (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) :=
  compatible h && fits a z && a.deadline.earlier t && !principalBegun a z h &&
    (r == .literal || !commenced r a z t h) && !settled r a z t h && !discrepancy a z t h && !principalReceipt a z t h

def Available (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) :=
  Consistent h ∧ Structure a z ∧ a.deadline.earlier t = true ∧
    ¬ PrincipalStart a z h ∧
    (r ≠ .literal → ∀ s, (startOf h = some s ∨ h.primary = some s) → ¬ Begun r a z t h s) ∧
    ¬ Settled r a z t h ∧ ¬ discrepancy a z t h = true ∧ ¬ ReceivedMain a z t h

theorem claim_iff (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History) :
    claim r a z t h = true ↔ Available r a z t h := by
  have w (x : Bool) : (!x) = true ↔ ¬ x = true := by cases x <;> decide
  simp only [claim,Available,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,w,
    starts_iff,commenced_iff,settled_iff,principal_iff,fits_iff,compatible_iff,and_assoc]
  by_cases e : r = .literal <;> simp [e]

theorem no_second (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History)
    (s : Settled r a z t h) : claim r a z t h = false := by
  simp [claim,(settled_iff _ _ _ _ _).mpr s]

theorem conflict (r : Rule) (a : Case) (z : Pair) (t : Moment) (h : History)
    (notLiteral : r ≠ .literal) (s : commenced r a z t h = true)
    (lh : claim .literal a z t h = true) :
    claim r a z t h = false ∧ claim .literal a z t h ≠ claim r a z t h := by
  have m : claim r a z t h = false := by simp [claim,notLiteral,s]
  simp [lh,m]

end Dogma.Optional.Time
