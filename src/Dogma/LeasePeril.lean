import Dogma.LeaseIdentity



set_option autoImplicit false
namespace Dogma.Foreign.LeasePeril
open Actor

inductive Cut where
  | byBreach | byRight | byOffer
  | beforeBreach | beforeRight | beforeOffer | beforeEnforcement
  deriving Repr, DecidableEq


def linked (l : Lease) (r : Frame) : Bool :=
  l.landlord == r.principal.debtor && l.lessee == r.proposal.what.giver &&
  l.pledgee == r.principal.creditor && l.secured == r.principal.key &&
  l.target == l.asset && l.securedDeal == r.principal.deal &&
  l.charged.earlier l.letAt && !l.consent &&
  l.defaultAt.through l.rightAt && l.rightAt.earlier l.foreclosure

def starts (c : Cut) (l : Lease) (p : Moment) : Bool :=
  match c with
  | .byBreach => l.letAt.through l.defaultAt
  | .byRight => l.letAt.through l.rightAt
  | .byOffer => l.letAt.through p
  | .beforeBreach => l.letAt.earlier l.defaultAt
  | .beforeRight => l.letAt.earlier l.rightAt
  | .beforeOffer => l.letAt.earlier p
  | .beforeEnforcement => l.letAt.earlier l.foreclosure && l.letAt.through p



def live (c : Cut) (s : EndPoint) (l : Lease) (r : Frame) : Bool :=
  linked l r && starts c l r.proposal.time && l.charged.earlier l.defaultAt &&
    l.rightAt.through r.proposal.time && r.proposal.time.earlier (endpoint s l)


def Before (a b : Moment) : Prop :=
  a.day < b.day ∨ a.day = b.day ∧ a.pos < b.pos

def By (a b : Moment) : Prop :=
  a.day < b.day ∨ a.day = b.day ∧ a.pos ≤ b.pos

def Parties (l : Lease) (r : Frame) : Prop :=
  l.landlord = r.principal.debtor ∧ l.lessee = r.proposal.what.giver ∧
  l.pledgee = r.principal.creditor ∧ l.secured = r.principal.key ∧
  l.target = l.asset ∧ l.securedDeal = r.principal.deal ∧ l.consent = false

def Timely (c : Cut) (l : Lease) (p : Moment) : Prop :=
  match c with
  | .byBreach => By l.letAt l.defaultAt
  | .byRight => By l.letAt l.rightAt
  | .byOffer => By l.letAt p
  | .beforeBreach => Before l.letAt l.defaultAt
  | .beforeRight => Before l.letAt l.rightAt
  | .beforeOffer => Before l.letAt p
  | .beforeEnforcement => Before l.letAt l.foreclosure ∧ By l.letAt p



def Window (s : EndPoint) (l : Lease) (p : Moment) : Prop :=
  s = .enforced ∧ Before l.charged l.letAt ∧ Before l.charged l.defaultAt ∧
  By l.defaultAt l.rightAt ∧
  By l.rightAt p ∧ Before p l.foreclosure

def Peril (c : Cut) (s : EndPoint) (l : Lease) (r : Frame) : Prop :=
  Parties l r ∧ Window s l r.proposal.time ∧ Timely c l r.proposal.time

theorem oldSetup (l : Lease) (r : Frame) :
    setup l r = (linked l r && starts .byBreach l r.proposal.time) := by
  apply Bool.eq_iff_iff.mpr
  simp only [setup, linked, starts, Bool.and_eq_true]
  exact ⟨fun ⟨⟨⟨q,d⟩,e⟩,f⟩ => ⟨⟨⟨q,e⟩,f⟩,d⟩, fun ⟨⟨⟨q,e⟩,f⟩,d⟩ => ⟨⟨⟨q,d⟩,e⟩,f⟩⟩

theorem oldOrder (l : Lease) (r : Frame) (h : setup l r = true) :
    l.charged.earlier l.defaultAt = true := by
  simp only [setup, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,z⟩,_⟩,d⟩,_⟩,_⟩ := h
  rw [Moment.before_iff] at z ⊢
  rw [Moment.through_iff] at d
  omega

theorem oldLive (s : EndPoint) (l : Lease) (r : Frame) :
    live .byBreach s l r = leased l r s := by
  unfold live leased
  rw [← oldSetup]
  cases h : setup l r with
  | false => rfl
  | true => rw [oldOrder l r h]; rfl

theorem early (c : Cut) (l : Lease) (r : Frame) :
    live c .rightArises l r = false := by
  have no : ¬ (l.rightAt.through r.proposal.time = true ∧
                r.proposal.time.earlier l.rightAt = true) := by
    rw [Moment.through_iff, Moment.before_iff]
    omega
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [live, endpoint, Bool.and_eq_true] at h
  exact no ⟨h.1.2,h.2⟩

theorem starts_iff (c : Cut) (l : Lease) (p : Moment) :
    starts c l p = true ↔ Timely c l p := by
  cases c <;> simp [starts, Timely, By, Before, Moment.through_iff, Moment.before_iff]

theorem live_iff (c : Cut) (s : EndPoint) (l : Lease) (r : Frame) :
    live c s l r = true ↔ Peril c s l r := by
  cases s with
  | rightArises => simp [early, Peril, Window]
  | enforced =>
    have links : linked l r = true ↔ Parties l r ∧ Before l.charged l.letAt ∧
        By l.defaultAt l.rightAt ∧ Before l.rightAt l.foreclosure := by
      simp [linked, Parties, Before, By, Moment.before_iff, Moment.through_iff,
        and_assoc, and_left_comm, and_comm]
    simp only [live, Bool.and_eq_true, links, starts_iff, endpoint,
      Moment.through_iff, Moment.before_iff, Peril, Window, By, Before]
    constructor
    · rintro ⟨⟨⟨⟨⟨a,z,d,_⟩,t⟩,u⟩,lo⟩,hi⟩
      exact ⟨a,⟨True.intro,z,u,d,lo,hi⟩,t⟩
    · rintro ⟨a,⟨_,z,u,d,lo,hi⟩,t⟩
      exact ⟨⟨⟨⟨⟨a,z,d,by omega⟩,t⟩,u⟩,lo⟩,hi⟩

theorem existsAtOffer {c : Cut} {s : EndPoint} {l : Lease} {r : Frame}
    (h : Peril c s l r) : By l.letAt r.proposal.time := by
  obtain ⟨_,⟨_,_,_,d,lo,_⟩,t⟩ := h
  cases c <;> simp only [Timely, By, Before] at * <;> omega

theorem enforcement_iff (s : EndPoint) (l : Lease) (r : Frame) :
    live .beforeEnforcement s l r = live .byOffer s l r := by
  apply Bool.eq_iff_iff.mpr
  rw [live_iff, live_iff]
  constructor
  · exact fun ⟨a,w,t⟩ => ⟨a,w,t.2⟩
  · rintro ⟨a,w,t⟩
    refine ⟨a,w,?_,t⟩
    obtain ⟨_,_,_,_,_,f⟩ := w
    simp only [Timely, By, Before] at f t ⊢
    omega


theorem breach_iff (s : EndPoint) (l : Lease) (r : Frame) :
    leased l r s = true ↔ live .byRight s l r = true ∧ By l.letAt l.defaultAt := by
  rw [← oldLive, live_iff, live_iff]
  constructor
  · rintro ⟨a,w,t⟩
    have d := w.2.2.2.1
    refine ⟨⟨a,w,?_⟩,t⟩
    simp only [Timely, By] at t d ⊢
    omega
  · exact fun ⟨⟨a,w,_⟩,t⟩ => ⟨a,w,t⟩

theorem right_iff (s : EndPoint) (l : Lease) (r : Frame) :
    live .byRight s l r = true ↔ live .byOffer s l r = true ∧ By l.letAt l.rightAt := by
  rw [live_iff, live_iff]
  exact ⟨fun h => ⟨⟨h.1,h.2.1,existsAtOffer h⟩,h.2.2⟩,
    fun ⟨⟨a,w,_⟩,t⟩ => ⟨a,w,t⟩⟩

end Dogma.Foreign.LeasePeril
