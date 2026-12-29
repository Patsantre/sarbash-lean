import Dogma.OriginationPapers
import Dogma.PromiseCreditPath




set_option autoImplicit false
namespace Dogma.Personal.OriginalReceipt
open Transfer Transfer.SuretyOutcome
open Transfer.Collateral (Case titleOf)
open Papers.Listing.Bundle (account unpaid)



def Applied (debt cap cash u : Nat) : Prop :=
  u ≤ debt ∧ u ≤ cap ∧ u ≤ cash ∧ (u = debt ∨ u = cap ∨ u = cash)

theorem applied_iff (d l x u : Nat) :
    Applied d l x u ↔ min (min d x) l = u := by
  unfold Applied
  omega



def atAmount (c : Cover) (a : Joint) (debt u : Nat) : Case :=
  let b := account c a debt
  {b with payment := {b.payment with paid := {b.payment.paid with attributed := u}},
          paid := {b.paid with price := u}}

def cap (c : Cover) (debt : Nat) := c.i.totalPaymentLimit.getD debt

theorem available (c a d u) :
    remaining (atAmount c a d u).payment = cap c d := by
  simp [remaining, atAmount, account, fund, cap]

def booked (c : Cover) (a : Joint) :=
  min (min (unpaid c a) a.actual.what.units) (cap c (unpaid c a))

def record (c a) := atAmount c a (unpaid c a) (booked c a)

theorem original (c a d u) :
    (atAmount c a d u).payment.paid = ⟨c.i.id, a.actual, u⟩ ∧
    (atAmount c a d u).payment.secured = c.original ∧
    (atAmount c a d u).payment.primary.b = {c.original with units := d} ∧
    (atAmount c a d u).claim = items d ∧
    (atAmount c a d u).paid.total = u := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def ready (c : Cover) (a : Joint) :=
  trace c a && c.full == .yes && c.terms.due.through a.actual.time

def Admissible (c : Cover) (a : Joint) :=
  Recorded c a ∧ c.full = .yes ∧ c.terms.due.through a.actual.time = true

theorem ready_iff (c a) : ready c a = true ↔ Admissible c a := by
  simp [ready, Admissible, journal, and_assoc]

def transfer (c : Cover) (a : Joint) :=
  if ready c a then titleOf (record c a) else none

theorem convey_iff (c a z) :
    transfer c a = some z ↔ Admissible c a ∧
      Papers.convey c.reading (record c a).payment (items (unpaid c a))
        (record c a).paid c.rules a.cut = some z := by
  change _ ↔ Admissible c a ∧ titleOf (record c a) = some z
  cases h : ready c a <;> simp [transfer, ← ready_iff, h]



def Established (c : Cover) (a : Joint) (z : Result) : Prop :=
  Admissible c a ∧ ∃ n, Received c.original a.actual.time a.previous n ∧ ∃ u,
    let d := c.original.units - n
    let b := atAmount c a d u
    Applied d (cap c d) a.actual.what.units u ∧
    Papers.bound b.payment (items d) b.paid = true ∧
    Exceptions.retains c.reading c.i .title c.rules = some true ∧
    Law b.payment a.cut ∧ made b.payment = z

theorem transfer_iff (c a z) : transfer c a = some z ↔ Established c a z := by
  rw [convey_iff, Papers.convey_iff]
  simp only [Established, ← received_iff, exists_eq_left', applied_iff]
  rfl

theorem titleFacts {c a z} (h : transfer c a = some z) :
    result (record c a).payment a.cut = some z :=
  (title ..).mpr ((Papers.convey_iff ..).mp ((convey_iff ..).mp h).2).2.2

theorem amounts {c a z} (h : transfer c a = some z) :
    z.successor = {c.original with creditor := c.i.surety, units := booked c a} ∧
    z.date = a.actual.time ∧ z.terms = c.terms ∧
    0 < z.successor.units ∧ z.successor.units = booked c a ∧
    Applied (unpaid c a) (cap c (unpaid c a)) a.actual.what.units z.successor.units ∧
    z.held + z.successor.units = unpaid c a ∧
    z.successor.units + (a.actual.what.units - booked c a) = a.actual.what.units ∧
    ∃ n, Received c.original a.actual.time a.previous n ∧
      n + z.held + z.successor.units = c.original.units := by
  have t := titleFacts h
  obtain ⟨_,_,_,_,terms,date,e,sum,_⟩ := extent _ _ _ t
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pay,_⟩ := ((title ..).mp t).1
  have pos : 0 < booked c a := pay.2.2.2.2.2.2.2.1
  change z.successor.units = booked c a at e
  change z.held + z.successor.units = unpaid c a at sum
  have al : Applied (unpaid c a) (cap c (unpaid c a)) a.actual.what.units z.successor.units :=
    (applied_iff ..).mpr e.symm
  refine ⟨(fixedInstrument _ _ _ t).2,date,terms,by omega,e,al,sum,?_,
    _,(received_iff ..).mp rfl,?_⟩
  · have le := al.2.2.1
    omega
  · unfold unpaid at sum
    omega

theorem payment {c a z} (h : transfer c a = some z) :
    (record c a).payment.paid = ⟨c.i.id,a.actual,z.successor.units⟩ ∧
    a.actual.what.giver = c.i.surety ∧ a.actual.what.recipient = c.original.creditor ∧
    a.actual.deal = c.original.deal ∧ a.actual.what.forKey = c.original.key ∧
    a.actual.what.object = c.original.object ∧ a.actual.time.through a.cut = true ∧
    c.original.creditor = c.i.creditor := by
  obtain ⟨_,sel,_,_,_,_,time,_,_,_,_,pay,_⟩ := ((title ..).mp (titleFacts h)).1
  obtain ⟨_,_,deal,key,g,r,obj,_⟩ := pay
  rw [(amounts h).2.2.2.2.1]
  exact ⟨rfl,g,r,deal,key,obj,time,((selected ..).mp sel).2.1⟩


def Fits (c : Cover) (a : Joint) : Prop :=
  min (unpaid c a) a.actual.what.units ≤ cap c (unpaid c a)

theorem asBefore (c a) (h : Fits c a) :
    record c a = account c a (unpaid c a) := by
  unfold record booked
  rw [Nat.min_eq_left h]
  rfl

theorem old_iff (c a z) :
    joint c a = some z ↔ Fits c a ∧ transfer c a = some z := by
  rw [solidary, convey_iff]
  simp only [← received_iff, exists_eq_left']
  constructor
  · rintro ⟨r,full,_,due,_,b,q,law,eq⟩
    have le := law.2.2.2.2.2.2.2.2.2.2.2.2.1
    have fits : Fits c a := by
      change min (unpaid c a) a.actual.what.units ≤
        remaining (atAmount c a (unpaid c a) 0).payment at le
      rwa [available] at le
    rw [asBefore c a fits]
    exact ⟨fits,⟨r,full,due⟩,(Papers.convey_iff ..).mpr ⟨b,q,law,eq⟩⟩
  · rintro ⟨fits,⟨r,full,due⟩,t⟩
    rw [asBefore c a fits] at t
    exact ⟨r,full,Nat.sub_le ..,due,by simp [standard,r.1],(Papers.convey_iff ..).mp t⟩

theorem before (c a) (early : a.cut.earlier a.actual.time = true) :
    transfer c a = none := by
  cases h : transfer c a with
  | none => rfl
  | some z =>
    have vis := (payment h).2.2.2.2.2.2.1
    rw [Moment.before_iff] at early
    rw [Moment.through_iff] at vis
    omega



def Usual (c : Cover) (q : Exceptions.Issue) : Prop :=
  Exceptions.unclear c.reading c.i q c.rules = false ∧
  ¬ ∃ x ∈ c.rules, x.target = c.i.id ∧ x.question = q ∧
    Exceptions.permit c.reading c.i q x.source = true ∧ x.suppress = true ∧ x.effective = .yes

theorem usual_iff (c : Cover) (q) :
    Exceptions.retains c.reading c.i q c.rules = some true ↔ Usual c q := by
  rw [Exceptions.resolved]
  simp only [Usual,← Exceptions.flag_iff,Bool.not_true,Bool.not_eq_true]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,Or.inl h.2,h.2⟩⟩



def Grounded (c : Cover) (a : Joint) (u : Nat) : Prop :=
  Admissible c a ∧ Usual c .title ∧ c.i.covers .principal = true ∧
  ∃ n, Received c.original a.actual.time a.previous n ∧
    let d := c.original.units - n
    Applied d (cap c d) a.actual.what.units u ∧ Law (atAmount c a d u).payment a.cut

theorem parts_iff (c a d u) (law : Law (atAmount c a d u).payment a.cut) :
    Papers.bound (atAmount c a d u).payment (items d) (atAmount c a d u).paid = true ↔
      c.i.covers .principal = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pay,_,le,pec,_⟩ := law
  constructor
  · intro v
    have bound := ((Papers.bound_iff ..).mp v).2.2.2.2.1
    have pos : 0 < u := pay.2.2.2.2.2.2.2.1
    change u ≤ Volume.slice (items d) c.i.covers .principal at bound
    cases g : c.i.covers .principal
    · simp [Volume.slice,g] at bound
      omega
    rfl
  intro cov
  apply (Papers.bound_iff ..).mpr
  refine ⟨pec,pay.2.2.2.2.2.2.1,rfl,rfl,?_,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  change u ≤ Volume.slice (items d) c.i.covers .principal
  simp only [Volume.slice,cov,if_true]
  exact le

theorem grounded_iff (c a u) :
    (∃ z, transfer c a = some z ∧ z.successor.units = u) ↔ Grounded c a u := by
  constructor
  · rintro ⟨z,h,rfl⟩
    obtain ⟨ok,b⟩ := (convey_iff ..).mp h
    obtain ⟨v,t,law,_⟩ := (Papers.convey_iff ..).mp b
    obtain ⟨_,_,_,_,eq,al,_⟩ := amounts h
    have cov := (parts_iff c a (unpaid c a) (booked c a) law).mp v
    refine ⟨ok,(usual_iff ..).mp t,cov,_,(received_iff ..).mp rfl,al,?_⟩
    rw [eq]
    exact law
  · rintro ⟨ok,t,cov,n,g,al,law⟩
    obtain rfl := (received_iff ..).mpr g
    obtain rfl := (applied_iff ..).mp al
    have valid := (parts_iff c a (unpaid c a) (booked c a) law).mpr cov
    have h := (convey_iff c a (made (record c a).payment)).mpr
      ⟨ok,(Papers.convey_iff ..).mpr ⟨valid,(usual_iff ..).mpr t,law,rfl⟩⟩
    exact ⟨_,h,(amounts h).2.2.2.2.1⟩

end Dogma.Personal.OriginalReceipt
