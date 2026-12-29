import Dogma.ForeignTender
import Dogma.EventKeys




set_option autoImplicit false
namespace Dogma.Offset
open Foreign

inductive Term where
  | on (date : Moment)
  | missing
  | demand
  deriving DecidableEq, Repr

def due (t : Moment) : Term → Bool
  | .on d => d.through t
  | _ => true

def Mature (t : Moment) (s : Term) :=
  s = .missing ∨ s = .demand ∨ ∃ d, s = .on d ∧ d.through t = true

theorem due_iff (t : Moment) (s : Term) : due t s = true ↔ Mature t s := by
  cases s <;> simp [due,Mature]

inductive Stop where
  | lifeHealth | lifelongSupport | alimony | statute | agreement
  deriving DecidableEq, Repr

structure Claim where
  b : Bond
  term : Term
  permittedEarly : Bool := false
  expiry : Option Moment := none
  bars : List Stop := []
  fungible : Bool := false
  deriving DecidableEq, Repr

def ready (x : Claim) (t : Moment) := x.permittedEarly || due t x.term

def barred (x : Claim) (t : Moment) :=
  x.expiry.any (fun last => last.earlier t)

theorem barred_iff (x : Claim) (t : Moment) :
    barred x t = true ↔ ∃ last, x.expiry = some last ∧ last.earlier t = true := by
  unfold barred
  cases x.expiry <;> simp [Option.any]

def reciprocal (a b : Bond) :=
  a.debtor == b.creditor && a.creditor == b.debtor

def tangible : Object → Bool
  | .thing _ => true
  | _ => false

theorem tangible_iff (o) : tangible o=true ↔ ∃ k, o=.thing k := by
  cases o <;> simp [tangible]

def sameKind (a b : Claim) :=
  a.b.object == b.b.object && (money a.b.object || (tangible a.b.object && a.fungible && b.fungible))

theorem kind_iff (a b : Claim) :
    sameKind a b = true ↔ a.b.object = b.b.object ∧
      ((∃ c, a.b.object = .money c) ∨ (∃ k, a.b.object=.thing k) ∧ a.fungible = true ∧ b.fungible = true) := by
  simp [sameKind,money_iff,tangible_iff,and_assoc]

theorem noWork (a b : Claim) (k : Nat) (w : a.b.object=.work k ∨ a.b.object=.service k ∨ a.b.object=.help k) :
    sameKind a b=false := by
  rcases w with w|w|w <;> simp [sameKind,w,tangible,money]



inductive Prescription where | both | author
  deriving DecidableEq, Repr
inductive Timing where | whenReceived | carryForward
  deriving DecidableEq, Repr

structure Reading where
  parties : Foreign.Reading := .listed
  expiry : Prescription := .both
  early : Timing := .whenReceived
  deriving DecidableEq, Repr

structure Statement where
  fromParty : Person
  toParty : Person
  active : Key
  passive : Key
  amount : Nat
  received : Option Moment
  deriving DecidableEq, Repr

structure Pair where
  passive : Claim
  active : Claim
  notice : Item Statement
  delegated : Option Tender := none
  deriving DecidableEq, Repr



def paperKeys (d : Pair) (t : Tender) : List Key :=
  d.notice.uid :: t.frame.proposal.uid ::
    (t.frame.directions.filter (fun z => z.time.through t.frame.proposal.time)).map Item.uid

def documented (d : Pair) (t : Tender) := EventKeys.distinct (paperKeys d t)

theorem documented_iff (d t) :
    documented d t=true ↔ EventKeys.Unique (paperKeys d t) := EventKeys.distinct_iff _

theorem ownNumbers (d t) (h : documented d t=true) :
    d.notice.uid≠t.frame.proposal.uid ∧
    ∀ z ∈ t.frame.directions, z.time.through t.frame.proposal.time=true →
      d.notice.uid≠z.uid ∧ t.frame.proposal.uid≠z.uid := by
  have ok := (documented_iff ..).mp h
  unfold paperKeys at ok
  cases ok with
  | add head rest =>
    cases rest with
    | add next _ =>
      refine ⟨fun eq => head (List.mem_cons.mpr (.inl eq)),?_⟩
      intro z mem when_
      have k : z ∈ t.frame.directions.filter (fun y => y.time.through t.frame.proposal.time) :=
        List.mem_filter.mpr ⟨mem,when_⟩
      exact ⟨fun e => head (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨z,k,e.symm⟩))),
        fun e => next (List.mem_map.mpr ⟨z,k,e.symm⟩)⟩




def termMatches (s : Term) (u : Moment) : Bool :=
  match s with
  | .on k => k == u
  | .missing | .demand => true

def usableCause (s : Term) (u : Moment) (r : Foreign.Reason) :=
  r != .overdue || s == Term.on u

theorem matches_iff (s k) : termMatches s k=true ↔
    s=.on k ∨ s=.missing ∨ s=.demand := by
  cases s <;> simp [termMatches]

theorem reason_iff (s u r) : usableCause s u r=true ↔ (r=.overdue → s=.on u) := by
  cases r <;> simp [usableCause]

def support (v : Foreign.Reading) (d : Pair) (t : Tender) :=
  t.frame.principal == d.passive.b &&
  t.frame.proposal.what.giver == d.active.b.creditor &&
  t.frame.proposal.time == d.notice.time && termMatches d.passive.term t.due &&
  inFull t && documented d t && usable t && t.frame.intact &&
  (grounds v t).any (usableCause d.passive.term t.due)

def Authorized (v : Foreign.Reading) (d : Pair) (t : Tender) :=
  t.frame.principal = d.passive.b ∧ t.frame.proposal.what.giver = d.active.b.creditor ∧
  t.frame.proposal.time = d.notice.time ∧
  (d.passive.term = .on t.due ∨ d.passive.term = .missing ∨ d.passive.term = .demand) ∧
  t.frame.proposal.what.units = t.frame.principal.units ∧ EventKeys.Unique (paperKeys d t) ∧ Proper t ∧ t.frame.intact=true ∧
  ∃ r, Cause v t r ∧ (r=.overdue → d.passive.term=.on t.due)

theorem support_iff (v : Foreign.Reading) (d : Pair) (t : Tender) :
    support v d t = true ↔ Authorized v d t := by
  simp [support,Authorized,documented_iff,matches_iff,usable_iff,List.any_eq_true,
    grounds_iff,reason_iff,inFull,and_assoc]

def address (v : Foreign.Reading) (d : Pair) :=
  d.active.b.debtor == d.passive.b.creditor &&
  (d.active.b.creditor == d.passive.b.debtor || d.delegated.any (support v d))

def Direction (v : Foreign.Reading) (d : Pair) :=
  d.active.b.debtor = d.passive.b.creditor ∧
    (d.active.b.creditor = d.passive.b.debtor ∨ ∃ t, d.delegated = some t ∧ Authorized v d t)

theorem direction_iff (v : Foreign.Reading) (d : Pair) :
    address v d = true ↔ Direction v d := by
  unfold address Direction
  cases d.delegated <;> simp [Option.any,support_iff]

theorem special_only (v : Foreign.Reading) (d : Pair)
    (h : address v d = true) (ir : reciprocal d.active.b d.passive.b = false) :
    ∃ t, d.delegated = some t ∧ Authorized v d t ∧
      t.frame.proposal.what.giver ≠ d.passive.b.debtor := by
  obtain ⟨h,g⟩ := (direction_iff _ _).mp h
  have ne : d.active.b.creditor ≠ d.passive.b.debtor := by
    intro e; simp [reciprocal,h,e] at ir
  obtain ⟨t,u,w⟩ := g.resolve_left ne
  exact ⟨t,u,w,w.2.1 ▸ ne⟩

def identified (d : Pair) :=
  let n := d.notice.what
  d.notice.deal == d.passive.b.deal && n.fromParty == d.active.b.creditor &&
  n.toParty == d.passive.b.creditor && n.active == d.active.b.key && n.passive == d.passive.b.key &&
  n.fromParty != n.toParty && d.passive.b.debtor != n.toParty && n.active != n.passive &&
  d.passive.b.conduct == .doAct && d.active.b.conduct == .doAct && decide (0 < n.amount)

def Identified (d : Pair) :=
  let n := d.notice.what
  d.notice.deal = d.passive.b.deal ∧ n.fromParty = d.active.b.creditor ∧
  n.toParty = d.passive.b.creditor ∧ n.active = d.active.b.key ∧ n.passive = d.passive.b.key ∧
  n.fromParty ≠ n.toParty ∧ d.passive.b.debtor ≠ n.toParty ∧ n.active ≠ n.passive ∧
  d.passive.b.conduct = .doAct ∧ d.active.b.conduct = .doAct ∧ 0 < n.amount

theorem identified_iff (d : Pair) : identified d = true ↔ Identified d := by
  simp [identified,Identified,and_assoc]

def available (v : Reading) (d : Pair) (atTime : Moment) :=
  ready d.active atTime && ready d.passive atTime &&
  d.active.bars.isEmpty && d.passive.bars.isEmpty && !barred d.active atTime &&
  (!barred d.passive atTime ||
    (v.expiry == .author && d.active.b.creditor == d.passive.b.debtor))

def Clear (v : Reading) (d : Pair) (k : Moment) :=
  (d.active.permittedEarly = true ∨ Mature k d.active.term) ∧
  (d.passive.permittedEarly = true ∨ Mature k d.passive.term) ∧
  d.active.bars = [] ∧ d.passive.bars = [] ∧
  (¬ ∃ e, d.active.expiry = some e ∧ e.earlier k = true) ∧
  ((¬ ∃ e, d.passive.expiry = some e ∧ e.earlier k = true) ∨
    (v.expiry = .author ∧ d.active.b.creditor = d.passive.b.debtor))

theorem available_iff (v : Reading) (d : Pair) (k : Moment) :
    available v d k = true ↔ Clear v d k := by
  have empty (xs : List Stop) : xs.isEmpty = true ↔ xs = [] := by
    cases xs <;> simp [List.isEmpty]
  simp only [available,Clear,ready,Bool.and_eq_true,Bool.or_eq_true,due_iff,empty,
    beq_iff_eq,← barred_iff]
  cases barred d.active k <;> cases barred d.passive k <;> simp [and_assoc]

def latest (a b : Moment) := if a.through b then b else a

theorem latest_iff (a b c : Moment) :
    (latest a b).through c = true ↔ a.through c = true ∧ b.through c = true := by
  unfold latest
  split <;> simp only [Moment.through_iff] at * <;> omega

def waitUntil (x : Claim) (a : Moment) :=
  match x.term with
  | .on t => if x.permittedEarly then a else latest a t
  | _ => a

theorem waitUntil_iff (x : Claim) (a c : Moment) :
    (waitUntil x a).through c = true ↔ a.through c = true ∧ ready x c = true := by
  unfold waitUntil ready
  cases x.term <;> cases x.permittedEarly <;> simp [latest_iff,due]



def operative (v : Reading) (d : Pair) (a : Moment) :=
  if v.early = .whenReceived then a else waitUntil d.passive (waitUntil d.active a)

theorem later_iff (v : Reading) (d : Pair) (a c : Moment)
    (h : v.early = .carryForward) :
    (operative v d a).through c = true ↔
      a.through c = true ∧ ready d.active c = true ∧ ready d.passive c = true := by
  simp [operative,h,waitUntil_iff,and_assoc]

def qualifies (v : Reading) (d : Pair) (cut : Moment) :=
  identified d && address v.parties d && sameKind d.active d.passive &&
  d.notice.what.received.any (fun atTime => d.notice.time.through atTime &&
    (operative v d atTime).through cut && available v d (operative v d atTime))

def Eligible (v : Reading) (d : Pair) (cut : Moment) :=
  Identified d ∧ Direction v.parties d ∧ d.active.b.object = d.passive.b.object ∧
    ((∃ c, d.active.b.object = .money c) ∨ (∃ k, d.active.b.object=.thing k) ∧ d.active.fungible = true ∧ d.passive.fungible = true) ∧
    ∃ k, d.notice.what.received = some k ∧ d.notice.time.through k = true ∧
      (operative v d k).through cut = true ∧ Clear v d (operative v d k)

theorem qualifies_iff (v : Reading) (d : Pair) (cut : Moment) :
    qualifies v d cut = true ↔ Eligible v d cut := by
  unfold qualifies Eligible
  cases d.notice.what.received <;>
    simp [identified_iff,direction_iff,kind_iff,Option.any,available_iff,and_assoc]

end Dogma.Offset
