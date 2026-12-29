import Dogma.TakeoverOrder






set_option autoImplicit false

namespace Dogma.PriorNotice
open Assumption.Takeover Secondary Secondary.Triangle
open Secondary.Means.Instant

structure Duty where
  act : Warning.Act
  since : Moment
  done : Bool
  deriving DecidableEq, Repr



structure Duties where
  warn : Duty
  involve : Option Duty
  deriving DecidableEq, Repr

def task (c : Claim) (i : Key) (t : Moment) (b : Bool) : Duty :=
  ⟨⟨c.file.relation.additional,c.file.relation.debt.debtor,i⟩,t,b⟩

def showDuties (c : Claim) (u : Notice.File) (z : Notice.At) : Duties :=
  ⟨task c c.demand.uid c.demand.time z.notified,
   u.suit.map (fun e => task c e.uid e.time z.joinedIfNeeded)⟩

def paired (x : Case) (c : Claim) (t : Moment) :=
  belongs x c.file c.demand.time &&
    effective x.scope x.text x.signed t == some (dateOf c.file) &&
    Presentation.Prefix.original c.file c.demand && Presentation.good c.file c.demand



def before (x : Case) (s : Order.Sources) (c : Claim) (a : Notice.File) (t : Moment) :
    Option (Order.Decision Duties) :=
  if paired x c t then
    (Notice.Attendance.atCut c a t).map fun z =>
      Order.screen s c.file c.demand.time (showDuties c (Notice.seen a t) z)
  else none

def Pair (x : Case) (c : Claim) (t : Moment) :=
  Chain x c.file c.demand.time ∧ Made x.scope x.text x.signed t (dateOf c.file) ∧
  (∃ d, c.file.facts.principal.term = .on d ∧ c.file.facts.birth.through d = true ∧
    addressed c.file.relation d c.demand.time c.file.history.request = true) ∧
  Presentation.Linked c.file c.demand

theorem pair_iff (x c t) : paired x c t = true ↔ Pair x c t := by
  simp [paired, Pair, linked, made, Presentation.Prefix.initial, Presentation.good_iff, and_assoc]

def Ready (x : Case) (s : Order.Sources) (c : Claim) (a : Notice.File) (t : Moment) :=
  Pair x c t ∧ Order.Applies s c.file c.demand.time ∧
  c.demand.time.through t = true ∧ (Notice.seen a t).complete = .yes ∧
  Notice.Attributed c (Notice.seen a t) ∧ Notice.Attendance.Incoming c.file.relation c.demand

def next (t : Moment) : Moment := ⟨t.day,t.pos+1⟩

def Warned (r : Warning.Process) (ls : List Warning.DeliveryRecord) (stop : Moment) :=
  ∃ e ∈ ls, Warning.Proper r e r.callId r.called stop

def Involved (r : Warning.Process) (js : List Warning.DeliveryRecord) (stop : Moment) :=
  ∀ i d, r.suit = some (i,d) → d.earlier stop = true →
    ∃ e ∈ js, Warning.Proper r e i d stop

theorem warned_iff (r ls stop) : Warning.informed r stop ls = true ↔ Warned r ls stop := by
  simp [Warning.informed, Warned, List.any_eq_true, Warning.good_iff]

theorem involved_iff (r js stop) : Warning.joined r stop js = true ↔ Involved r js stop := by
  cases h : r.suit with
  | none => simp [Warning.joined, Involved, h, Option.all]
  | some u =>
    obtain ⟨i,d⟩ := u
    cases k : d.earlier stop <;>
      simp [Warning.joined, Involved, h, k, Option.all, List.any_eq_true, Warning.good_iff]



def Expected (c : Claim) (u : Notice.File) (t : Moment) (out : Duties) :=
  let r := Notice.relation c u
  ∃ w j : Bool, (w = true ↔ Warned r u.letters (next t)) ∧
    (j = true ↔ Involved r u.joins (next t)) ∧
    out.warn = ⟨⟨r.obligation.additional,r.obligation.debt.debtor,r.callId⟩,r.called,w⟩ ∧
    out.involve = u.suit.map (fun e =>
      ⟨⟨r.obligation.additional,r.obligation.debt.debtor,e.uid⟩,e.time,j⟩)

def status (c : Claim) (u : Notice.File) (t : Moment) : Notice.At :=
  let r := Notice.relation c u
  ⟨Warning.informed r (next t) u.letters,r.suit.isSome,Warning.joined r (next t) u.joins⟩

theorem expected_iff (c u t z) : Expected c u t z ↔ showDuties c u (status c u t) = z := by
  have b (i j : Bool) : (i = true ↔ j = true) ↔ i = j := by cases i <;> cases j <;> decide
  cases z
  simp only [Expected, ←warned_iff, ←involved_iff, b, showDuties, status,
    task, Notice.relation, process, Duties.mk.injEq]
  constructor
  · rintro ⟨_,_,rfl,rfl,u,w⟩
    exact ⟨u.symm,w.symm⟩
  · exact fun h => ⟨_,_,rfl,rfl,h.1.symm,h.2.symm⟩

theorem before_iff (x s c a t z) : before x s c a t = some (.ordinary z) ↔
    Ready x s c a t ∧ Expected c (Notice.seen a t) t z := by
  rw [expected_iff]
  by_cases h : paired x c t = true
  · simp only [before, h, if_true, Option.map_eq_some', Notice.Attendance.factsAt,
      Order.procedure, Ready, (pair_iff ..).mp h, true_and]
    constructor
    · rintro ⟨_,⟨d,k,i,b,rfl⟩,q,e⟩
      exact ⟨⟨q,d,k,i,b⟩,e⟩
    · rintro ⟨⟨q,d,k,i,b⟩,e⟩
      exact ⟨_,⟨d,k,i,b,rfl⟩,q,e⟩
  · simp [before, h, Ready, ←pair_iff]

theorem distinct (x : Case) (c : Claim) (h : Chain x c.file c.demand.time) :
    x.text.ref.original ≠ x.text.ref.creditor ∧ x.text.ref.original ≠ x.text.ref.incoming ∧
    x.text.ref.creditor ≠ x.text.ref.incoming := by
  obtain ⟨_,_,_,_,w,_⟩ := h.1.2.1
  exact w.2.2.1

theorem addresses {x s c a t z} (h : before x s c a t = some (.ordinary z)) :
    let f := c.file.history.request
    f.what.creditor = x.text.ref.creditor ∧ f.what.debtor = x.text.ref.incoming ∧
    f.time.earlier c.demand.time = true ∧ c.demand.what.principalCall = f.uid ∧
    c.demand.what.sender = x.text.ref.creditor ∧ c.demand.what.against = x.text.ref.original ∧
    c.demand.what.debt = f.what.key ∧ c.demand.time.through t = true ∧
    z.warn.act = ⟨x.text.ref.original,x.text.ref.incoming,c.demand.uid⟩ ∧
    z.warn.since = c.demand.time ∧
    (∀ e, (Notice.seen a t).suit = some e →
      ∃ b, z.involve = some ⟨⟨x.text.ref.original,x.text.ref.incoming,e.uid⟩,e.time,b⟩) := by
  obtain ⟨⟨⟨ch,_,⟨_,_,_,first⟩,link⟩,_,whenD,_⟩,_,j,_,_,w,k⟩ := (before_iff ..).mp h
  obtain ⟨_,key,cr,db,_,_,_,dt,_⟩ := (addressed_iff ..).mp first
  obtain ⟨_,sender,against,debt,pr,_⟩ := link
  obtain ⟨o,n,l,_⟩ := follows _ _ _ ((started ..).mpr ch.1)
  rw [ch.2.1] at key cr db sender against debt
  refine ⟨cr.symm.trans l,db.symm.trans n,dt,pr,sender.trans l,against.trans o,
    debt.trans key.symm,whenD,?_,?_,?_⟩
  · simp only [w, Notice.relation, process, ch.2.1, o, n]
  · rw [w]; rfl
  · intro e u
    exact ⟨j,by simp only [k,u,Option.map,Notice.relation,process,ch.2.1,o,n]⟩

theorem visibleSuit {a t e} (h : (Notice.seen a t).suit = some e) :
    e.time.through t = true := by
  simp only [Notice.seen, Option.filter] at h
  cases g : a.suit with
  | none => simp [g] at h
  | some z =>
    cases w : z.time.through t <;> simp [g,w] at h
    exact h ▸ w


theorem bothPending_iff (x s c a t e) (suit : (Notice.seen a t).suit = some e) :
    before x s c a t = some (.ordinary
      ⟨task c c.demand.uid c.demand.time false, some (task c e.uid e.time false)⟩) ↔
    Ready x s c a t ∧
    (¬ Warned (Notice.relation c (Notice.seen a t)) (Notice.seen a t).letters (next t)) ∧
    ¬ ∃ j ∈ (Notice.seen a t).joins,
      Warning.Proper (Notice.relation c (Notice.seen a t)) j e.uid e.time (next t) := by
  have seen : e.time.earlier (next t) = true :=
    (Plural.Active.by_now e.time t).trans (visibleSuit suit)
  rw [before_iff, expected_iff, ← warned_iff]
  simp [showDuties, status, task, suit, Notice.relation, process, Warning.joined,
    Option.all, seen, List.any_eq_true, Warning.good_iff]
  intro _ _
  rw [← Bool.not_eq_true, List.any_eq_true]
  simp [Warning.good_iff]

end Dogma.PriorNotice
