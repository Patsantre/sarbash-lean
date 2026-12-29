import Dogma.LeaseIdentity
import Dogma.CashObligation



set_option autoImplicit false
namespace Dogma.Foreign.HelperBasis
open Actor




structure Purchase where
  buyer : Person
  seller : Person
  neighbour : Person
  ordered : Key
  arrived : Key
  orderAt : Moment
  arrival : Moment
  awayOnUrgentBusiness : Bool
  outOfFriendship : Bool
  knowsFirmIntention : Bool
  ownRisk : Bool
  deriving Repr, DecidableEq




structure Sublet where
  landlord : Person
  tenant : Person
  occupant : Person
  dwelling : Key
  occupied : Key
  parent : Deal
  needsUse : Bool
  longAt : Moment
  ends : Option Moment
  deriving Repr, DecidableEq

inductive Story where
  | fertilizer (p : Purchase)
  | housing (h : Sublet)
  | securedCredit (owner : Person) (l : Lease)
  deriving Repr, DecidableEq

structure Exhibit where
  debt : Bond
  offer : Item Delivery
  story : Story
  deriving Repr, DecidableEq



structure File where
  frame : Frame
  due : Moment
  excuseDelay : Bool := false
  personal : List Source := []
  otherDefect : Bool := false
  exhibit : Option Exhibit := none
  deriving Repr, DecidableEq

def plain (f : File) : Tender :=
  {frame := f.frame, due := f.due, excuseDelay := f.excuseDelay,
   selectPerson := f.personal, elsewhereDefective := f.otherDefect}

def valid (f : File) :=
  let r := f.frame
  r.principal.debtor != r.principal.creditor && r.intact && r.remote && r.same &&
    r.principal.basis == .agreement && cashBond r.principal && inFull (plain f) &&
    f.due.through r.proposal.time && !f.otherDefect

def Within (f : File) : Prop :=
  f.frame.principal.debtor ≠ f.frame.principal.creditor ∧ f.frame.intact = true ∧
  Outsider f.frame ∧ Same f.frame ∧ f.frame.principal.basis = .agreement ∧
  f.frame.principal.conduct = .doAct ∧ (∃ k, f.frame.principal.object = .money k) ∧
  f.frame.proposal.what.units = f.frame.principal.units ∧
  f.due.through f.frame.proposal.time = true ∧ f.otherDefect = false

theorem valid_iff (f) : valid f = true ↔ Within f := by
  simp [valid, Within, cashBond_iff, inFull, plain, remote_iff, same_iff, and_assoc]

def care (r : Frame) (p : Purchase) :=
  p.buyer == r.principal.debtor && p.seller == r.principal.creditor &&
  p.neighbour == r.proposal.what.giver && p.ordered == p.arrived &&
  p.orderAt.earlier p.arrival && p.arrival.through r.proposal.time &&
  p.awayOnUrgentBusiness && p.outOfFriendship && p.knowsFirmIntention && p.ownRisk

def ForBuyer (r : Frame) (p : Purchase) : Prop :=
  p.buyer = r.principal.debtor ∧ p.seller = r.principal.creditor ∧
  p.neighbour = r.proposal.what.giver ∧ p.ordered = p.arrived ∧
  p.orderAt.earlier p.arrival = true ∧ p.arrival.through r.proposal.time = true ∧
  p.awayOnUrgentBusiness = true ∧ p.outOfFriendship = true ∧
  p.knowsFirmIntention = true ∧ p.ownRisk = true

theorem care_iff (r p) : care r p = true ↔ ForBuyer r p := by
  simp [care, ForBuyer, and_assoc]




def housing (f : File) (h : Sublet) : Tenants.Housing :=
  let b := f.frame.principal
  ⟨⟨h.tenant,h.occupant,h.occupied,b.deal,b.key,h.landlord,h.needsUse,
    h.parent == b.deal⟩,h.dwelling,b,h.longAt,h.ends⟩

def ForHome (f : File) (h : Sublet) : Prop :=
  h.occupied = h.dwelling ∧ h.tenant = f.frame.principal.debtor ∧
  h.occupant = f.frame.proposal.what.giver ∧ h.landlord = f.frame.principal.creditor ∧
  h.needsUse = true ∧ h.parent = f.frame.principal.deal ∧
  f.frame.intact = true ∧ ¬Commissioned f.frame ∧ Arrears (plain f) ∧
  f.due.earlier h.longAt = true ∧ h.longAt.through f.frame.proposal.time = true ∧
  ∀ d, h.ends = some d → f.frame.proposal.time.earlier d = true

theorem home_iff (f h) : Tenants.active (housing f h) (plain f) = true ↔ ForHome f h := by
  cases e : h.ends <;>
    simp [Tenants.active, housing, wantsToKeep, ForHome, e, arrears_iff,
      plain, ← assigned_iff, and_assoc]



inductive Interest where
  | forBuyer | keepHome | keepLease
  deriving Repr, DecidableEq

def identify (f : File) (s : EndPoint) : Story → Option Interest
  | .fertilizer p => if care f.frame p then some .forBuyer else none
  | .housing h => if Tenants.active (housing f h) (plain f) then some .keepHome else none
  | .securedCredit owner l =>
    if owner == f.frame.principal.debtor && f.due.through l.defaultAt &&
        leased l f.frame s then some .keepLease else none

def Facts (f : File) (s : EndPoint) (k : Interest) : Story → Prop
  | .fertilizer p => ForBuyer f.frame p ∧ k = .forBuyer
  | .housing h => ForHome f h ∧ k = .keepHome
  | .securedCredit owner l =>
    owner = f.frame.principal.debtor ∧ f.due.through l.defaultAt = true ∧
    LiveRisk l f.frame s ∧ k = .keepLease

theorem identify_iff (f s k a) : identify f s a = some k ↔ Facts f s k a := by
  cases a <;> simp only [identify, Facts] <;> split <;>
    simp_all [care_iff, home_iff, leased_iff, and_assoc, eq_comm (a := k)]

def unasked (f : File) (x : Exhibit) :=
  valid f && !f.frame.assigned &&
  x.debt == f.frame.principal && x.offer == f.frame.proposal

def interest (f : File) (s : EndPoint) : Option Interest :=
  f.exhibit.bind fun x => if unasked f x then identify f s x.story else none



def Justified (f : File) (s : EndPoint) (k : Interest) : Prop :=
  Within f ∧ ¬Commissioned f.frame ∧ ∃ x, f.exhibit = some x ∧
    x.debt = f.frame.principal ∧ x.offer = f.frame.proposal ∧ Facts f s k x.story

theorem interest_iff (f s k) : interest f s = some k ↔ Justified f s k := by
  simp only [interest, Justified, Option.bind_eq_some]
  have step (x : Exhibit) : (if unasked f x then identify f s x.story else none) = some k ↔
      unasked f x = true ∧ Facts f s k x.story := by
    rw [← identify_iff]
    split <;> simp_all
  simp only [step]
  simp only [unasked, Bool.and_eq_true, beq_iff_eq, valid_iff, and_assoc,
    Bool.not_eq_true', ← assigned_iff]
  constructor
  · rintro ⟨x, e, a, b, c, d, g⟩
    exact ⟨a, by simp [b], x, e, c, d, g⟩
  · rintro ⟨a, b, x, e, c, d, g⟩
    exact ⟨x, e, a, by simpa using b, c, d, g⟩



inductive Assessment where
  | excludesInStrictSense (why : Interest)
  | unaddressed
  deriving Repr, DecidableEq

def assess (f : File) (s : EndPoint) : Assessment :=
  match interest f s with
  | some k => .excludesInStrictSense k
  | none => .unaddressed

theorem strict_iff (f s k) :
    assess f s = .excludesInStrictSense k ↔ Justified f s k := by
  rw [← interest_iff]
  cases h : interest f s <;> simp [assess, h]

theorem limit_iff (f s) : assess f s = .unaddressed ↔ ¬ ∃ k, Justified f s k := by
  simp only [← interest_iff]
  cases h : interest f s <;> simp [assess, h]

theorem housing_delay (f s) (h : Justified f s .keepHome) : Arrears (plain f) := by
  obtain ⟨_,_,⟨_,_,story⟩,_,_,_,q⟩ := h
  cases story <;> simp [Facts] at q
  exact q.2.2.2.2.2.2.2.2.1

theorem early_limit (f) : ¬ Justified f .rightArises .keepLease := by
  rintro ⟨_,_,⟨_,_,story⟩,_,_,_,q⟩
  cases story <;> simp [Facts, ←leased_iff, premature] at q

end Dogma.Foreign.HelperBasis
