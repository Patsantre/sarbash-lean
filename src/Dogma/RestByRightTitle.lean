import Dogma.PropertyClosing





set_option autoImplicit false
namespace Dogma.Substitute.Receipt.RestByRight
open Cession
open Closing (Assignment)


structure Pact where
  key : Key
  debt : Key
  giver : Person
  receiver : Person
  date : Moment
  purpose : Purpose
  portion : Option (Right × Nat)
  goods : List Key
  deriving DecidableEq, Repr

structure Deed where
  x : Assignment
  trace : Arrival
  deriving DecidableEq, Repr



structure Standing where
  accord : Bool
  cession : Bool
  deriving DecidableEq, Repr

def tied (p : Pact) (b : Bond) (a : Deed) :=
  let m := a.x.move
  let e := a.trace.receipt
  matchesReceipt a.trace && a.trace.agreement == p.key &&
  e.deal == b.deal && e.what == ⟨b.key,b.debtor,b.creditor,.right a.x.right.b.key,1⟩ &&
  m.old == b.debtor && m.next == b.creditor && m.id == e.uid && m.date == e.time &&
  p.date.through m.date && a.x.terms.sale == ⟨false,false⟩

def Tied (p : Pact) (b : Bond) (a : Deed) :=
  let e := a.trace.receipt
  a.trace.dispatched.uid = e.uid ∧ a.trace.dispatched.deal = e.deal ∧
  a.trace.dispatched.what = e.what ∧ a.trace.dispatched.time.through e.time = true ∧
  a.trace.agreement = p.key ∧ e.deal = b.deal ∧
  e.what = ⟨b.key,b.debtor,b.creditor,.right a.x.right.b.key,1⟩ ∧
  a.x.move.old = b.debtor ∧ a.x.move.next = b.creditor ∧
  a.x.move.id = e.uid ∧ a.x.move.date = e.time ∧
  p.date.through a.x.move.date = true ∧ a.x.terms.sale = ⟨false,false⟩

theorem tied_iff (p b a) : tied p b a = true ↔ Tied p b a := by
  simp [tied,Tied,matchesReceipt,and_assoc]



def restriction (x : Assignment) :=
  {x.terms with release := yes x.move x.move.debtor x.move.date x.facts.approvals}

def dispute (x : Assignment) (t : Moment) :=
  Ban.assess .systematic .listed x.right x.move t (restriction x)

theorem contractual (x : Assignment) (t : Moment) (cash : Foreign.cashBond x.right.b = true) :
    (dispute x t).ground = false ∧ (dispute x t).defeated = false ∧
    (dispute x t).terminateOnClause = some false ∧
    ((dispute x t).liabilityPreserved = true ↔
      Cession.inspect x.right x.move t = .pass ∧ Ban.breach .listed (restriction x) = true) :=
  Ban.money _ _ _ _ _ cash



inductive Position where
  | waiting
  | absent
  | mismatch
  | ineffective
  | checked (result : Cession.Result)
  deriving DecidableEq, Repr

def adjudicate (asset : Option Right) (v : Standing) (x : Assignment) : Position :=
  if asset.isNone then .absent
  else if asset != some x.right then .mismatch
  else if v.cession then .checked (Closing.pass x)
  else .ineffective

def position (asset : Option Right) (v : Standing) (a : Option Deed) (t : Moment) :=
  match a with
  | none => Position.waiting
  | some u => if u.x.move.date.through t then adjudicate asset v u.x else .waiting

def Position.share : Position → Option Share
  | .checked (.shifted s) => some s
  | _ => none




def Passed (asset : Option Right) (v : Standing) (x : Assignment) (s : Share) :=
  asset = some x.right ∧ v.cession = true ∧
  Votes.lawfulSubject x.right x.move x.bargain.quantity x.facts = true ∧
  Votes.Permitted x.right x.move x.bargain.quantity x.facts ∧
  Cession.Change x.right ⟨x.move,.agreement x.bargain,some x.move.date⟩ x.move.date true s

theorem adjudicate_iff (asset v x s) :
    (adjudicate asset v x).share = some s ↔ Passed asset v x s := by
  have k : Closing.pass x = .shifted s ↔
      Votes.lawfulSubject x.right x.move x.bargain.quantity x.facts = true ∧
      Votes.Permitted x.right x.move x.bargain.quantity x.facts ∧
      Cession.Change x.right ⟨x.move,.agreement x.bargain,some x.move.date⟩ x.move.date true s := by
    simp [Closing.pass,Votes.title_iff]
  unfold Passed
  rw [← k]
  cases asset with
  | none => simp [adjudicate,Position.share]
  | some r =>
    by_cases e : r = x.right
    · subst r
      cases hv : v.cession <;> cases hc : Closing.pass x <;>
        simp [adjudicate,Position.share,hv,hc]
    · simp [adjudicate,Position.share,e]

theorem position_iff (asset v a t s) :
    (position asset v a t).share = some s ↔
    ∃ u, a = some u ∧ u.x.move.date.through t = true ∧ Passed asset v u.x s := by
  cases a with
  | none => simp [position,Position.share]
  | some u =>
    cases e : u.x.move.date.through t <;>
      simp [position,e,adjudicate_iff,show Position.waiting.share = none from rfl]

theorem split {asset v x s} (h : Passed asset v x s) :
    Cession.Split x.right x.move x.bargain.quantity s ∧
    0 < x.bargain.quantity ∧ x.bargain.quantity ≤ x.right.b.units ∧
    x.right.b.creditor = x.move.old ∧ x.right.b.debtor = x.move.debtor ∧
    x.move.debtor ≠ x.move.next ∧ x.move.old ≠ x.move.debtor ∧
    x.bargain.willGive = true ∧ x.bargain.willTake = true := by
  obtain ⟨_,_,_,⟨_,_,_,pos,le,_⟩,_,_,m,_,_,w,_,_,sp⟩ := h
  change Cession.Split x.right x.move (min x.right.b.units x.bargain.quantity) s at sp
  rw [Nat.min_eq_right le] at sp
  exact ⟨sp,pos,le,m.2.2.2.1,m.2.2.1,m.2.2.2.2.2.1,m.2.2.2.2.2.2,w.2.2⟩

theorem balances {asset v x s} (h : Passed asset v x s) :
    s.prior = {x.right with b := {x.right.b with units := x.right.b.units - x.bargain.quantity}} ∧
    s.acquired = {x.right with b := {x.right.b with creditor := x.move.next, units := x.bargain.quantity}} ∧
    s.prior.b.units + s.acquired.b.units = x.right.b.units ∧
    (0 < s.prior.b.units ↔ x.bargain.quantity < x.right.b.units) ∧
    s.source = x.move.id ∧ s.atDate = x.move.date := by
  obtain ⟨⟨l,r,e⟩,_,le,_⟩ := split h
  refine ⟨l,r,?_,?_,e⟩ <;> simp only [l,r] <;> omega

theorem cashPart {asset v x s} (h : Passed asset v x s)
    (cash : Foreign.cashBond x.right.b = true) (part : x.bargain.quantity < x.right.b.units) :
    x.facts.cashPartBan = false := by
  have ok := h.2.2.2.1.2.2.2.2.2
  rcases ok with all | allowed
  · exact False.elim ((Nat.ne_of_lt part) all)
  have q := (Votes.partial_iff ..).mpr allowed
  simpa [Votes.partialOK,cash] using q

end Dogma.Substitute.Receipt.RestByRight
