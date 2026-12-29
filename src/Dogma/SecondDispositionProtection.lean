import Dogma.SecondDispositionPair
import Dogma.CessionBalanceProof

set_option autoImplicit false

namespace Dogma.Cession.SecondDisposition
open AuthorityThen Warranty.Classification Bank.Remainder




def refund (x : Offer) (v : View) (grounds : List Request) (mode : Return.Test)
    (prices : Option Exchange.Entries) : Option Nat := do
  guard (Return.applies mode false (!grounds.isEmpty))
  let ps ← prices
  let p ← Exchange.term x.file
  guard (Exchange.entries x.file p v.cut ps)
  let n := x.doc.right.b.units
  Return.refund .entire (volume p.bond v.cut ps) n n

def Refund (x : Offer) (v : View) (grounds : List Request) (mode : Return.Test)
    (prices : Option Exchange.Entries) (amount : Nat) :=
  mode = .list ∧ (∃ w, w ∈ grounds) ∧ 0 < x.doc.right.b.units ∧
    ∃ ps p, prices = some ps ∧ Exchange.term x.file = some p ∧
      0 < p.bond.units ∧ x.file.m.date.through p.due = true ∧ Trace.Admissible ps ∧
      (∀ e ∈ ps, e.uid ≠ x.file.m.id ∧ x.file.m.date.through e.time = true ∧
        e.time.through v.cut = true ∧ Qualifies p.bond e) ∧
      Received p.bond v.cut ps amount ∧ amount ≤ p.bond.units

theorem refund_iff (x v grounds mode prices n) :
    refund x v grounds mode prices = some n ↔ Refund x v grounds mode prices n := by
  have someGround : (∃ w, w ∈ grounds) ↔ grounds.isEmpty = false := by
    cases grounds with
    | nil => simp [List.isEmpty]
    | cons w ws => exact ⟨fun _ => rfl, fun _ => ⟨w,by simp⟩⟩
  simp only [Refund, someGround, ← received_iff]
  cases mode <;> cases h : grounds.isEmpty <;>
    simp [h,refund,Return.applies,guard,Option.bind_eq_some,Exchange.entries_iff,
      Return.valuation,Return.Value, and_assoc]
  constructor
  · rintro ⟨ps,i,p,t,a,b,c,d,e,f,rfl⟩
    exact ⟨f,ps,i,p,t,a,b,c,d,rfl,e⟩
  · rintro ⟨f,ps,i,p,t,a,b,c,d,rfl,e⟩
    exact ⟨ps,i,p,t,a,b,c,d,e,f,rfl⟩



structure Records where
  firstPrice : Option Exchange.Entries := none
  secondPrice : Option Exchange.Entries := none
  payments : Option Exchange.Entries := none
  mail : Mail.Box := ⟨.writing,[],[]⟩
  inventory : Evidence := .unknown
  mode : Return.Test := .list

structure Collection where
  account : Account
  pastDue : Bool
  defence : Defence
  deriving DecidableEq, Repr




def collect (m : Move) (v : View) (z : Share) (r : Records) : Option Collection := do
  let ps ← r.payments
  guard (Warranty.clean z v.cut ps)
  let a := balance z.acquired.b v.cut ps
  return ⟨a,z.acquired.terms.due.earlier v.cut,
    decideProof r.mail m v.cut a.openAmount r.inventory⟩

def CollectionFacts (m : Move) (v : View) (z : Share) (r : Records) (y : Collection) :=
  (∃ ps, r.payments = some ps ∧ Warranty.clean z v.cut ps = true ∧
    ∃ n, Received z.acquired.b v.cut ps n ∧ Balances z.acquired.b.units n y.account) ∧
  y.pastDue = z.acquired.terms.due.earlier v.cut ∧
  Justified r.mail m v.cut y.account.openAmount r.inventory y.defence

theorem collect_iff (m v z r y) :
    collect m v z r = some y ↔ CollectionFacts m v z r y := by
  cases y
  cases h : r.payments with
  | none => simp [collect,CollectionFacts,h]
  | some ps =>
    cases c : Warranty.clean z v.cut ps <;>
      simp [collect,CollectionFacts,h,c,guard,← balance_iff,← decide_iff]
    rintro rfl
    simp [eq_comm]

abbrev Posting := Share × List Bond

structure Row where
  promise : Option Bond
  signatures : Evidence

  reportedPower : Evidence
  transfer : Option Posting
  collection : Option Collection
  unperformed : Option Bond
  claims : List Request
  priceBack : Option Nat
  deriving DecidableEq, Repr

structure Answer where
  earlier : Row
  later : Row
  deriving DecidableEq, Repr

private def line (x : Offer) (v : View) (rs : List Roll) (move : Option Posting)
    (missed : Bool) (ws : List Request) (ps : Option Exchange.Entries) (r : Records) : Row :=
  ⟨duty x v,Holder.Document.both x.doc v.known x.sale.proofs,reports x.doc v.known rs,
   move,move.bind (fun p => collect x.doc.m v p.1 r),
   if missed then duty x v else none,ws,refund x v ws r.mode ps⟩




def evaluate (q : Case) (r : Records := {}) : Answer :=
  ⟨line q.a q.view q.rolls (first q) (failed q.a q.view q.rolls)
      (earlierRequests q) r.firstPrice r,
   line q.c q.view q.rolls (second q) (failed q.c q.view q.rolls || repeated q)
      (requests q) r.secondPrice r⟩

theorem claims_iff (q r w) :
    (w ∈ (evaluate q r).earlier.claims ↔ Defect q.a q.view q.rolls ∧ w = direct q.a) ∧
    (w ∈ (evaluate q r).later.claims ↔ (Repetition q ∧ w = previous q) ∨
      (Defect q.c q.view q.rolls ∧ w = direct q.c)) :=
  ⟨personal_iff ..,requests_iff ..⟩

theorem transfer_iff (q r z ys) :
    ((evaluate q r).earlier.transfer = some (z,ys) ↔ Earlier q z ys) ∧
    ((evaluate q r).later.transfer = some (z,ys) ↔ Second q z ys) :=
  ⟨earlier_iff ..,second_iff ..⟩

theorem unperformed_iff (q r b) :
    ((evaluate q r).earlier.unperformed = some b ↔
      Failure q.a q.view q.rolls ∧ (evaluate q r).earlier.promise = some b) ∧
    ((evaluate q r).later.unperformed = some b ↔
      (Failure q.c q.view q.rolls ∨ Repetition q) ∧ (evaluate q r).later.promise = some b) := by
  have select (c : Bool) (x : Option Bond) :
      (if c then x else none) = some b ↔ c = true ∧ x = some b := by cases c <;> simp
  simp only [evaluate,line,select,Bool.or_eq_true,failed_iff,repeated_iff,and_self]

theorem collection_iff (q r y) :
    ((evaluate q r).earlier.collection = some y ↔
      ∃ z ys, Earlier q z ys ∧ CollectionFacts q.a.doc.m q.view z r y) ∧
    ((evaluate q r).later.collection = some y ↔
      ∃ z ys, Second q z ys ∧ CollectionFacts q.c.doc.m q.view z r y) := by
  have pairs (p : Posting → Prop) : (∃ u, p u) ↔ ∃ z ys, p (z,ys) := by
    constructor
    · rintro ⟨⟨z,ys⟩,h⟩; exact ⟨z,ys,h⟩
    · rintro ⟨z,ys,h⟩; exact ⟨(z,ys),h⟩
  simp only [evaluate,line,Option.bind_eq_some,pairs,earlier_iff,second_iff,
    collect_iff,and_self]

theorem price_iff (q r n) :
    ((evaluate q r).earlier.priceBack = some n ↔
      Refund q.a q.view (earlierRequests q) r.mode r.firstPrice n) ∧
    ((evaluate q r).later.priceBack = some n ↔ Refund q.c q.view (requests q) r.mode r.secondPrice n) :=
  ⟨refund_iff ..,refund_iff ..⟩



theorem paymentsIndependent (q : Case) (r s : Records) :
    (evaluate q r).earlier.claims = (evaluate q s).earlier.claims ∧
    (evaluate q r).later.claims = (evaluate q s).later.claims ∧
    (evaluate q r).earlier.unperformed = (evaluate q s).earlier.unperformed ∧
    (evaluate q r).later.unperformed = (evaluate q s).later.unperformed ∧
    (evaluate q r).earlier.transfer = (evaluate q s).earlier.transfer ∧
    (evaluate q r).later.transfer = (evaluate q s).later.transfer :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem promise_iff (q r b) :
    ((evaluate q r).earlier.promise = some b ↔ Bound q.a q.view ∧ b = q.a.doc.exchange.title) ∧
    ((evaluate q r).later.promise = some b ↔ Bound q.c q.view ∧ b = q.c.doc.exchange.title) :=
  ⟨duty_iff ..,duty_iff ..⟩




theorem fulfilled (q : Case) (r : Records) :
    ((evaluate q r).earlier.transfer ≠ none →
      (evaluate q r).earlier.unperformed = none ∧ (evaluate q r).earlier.claims = []) ∧
    ((evaluate q r).later.transfer ≠ none →
      (evaluate q r).later.unperformed = none ∧ (evaluate q r).later.claims = []) := by
  have clear (x : Offer) (h : failed x q.view q.rolls ≠ true) :
      personal x q.view q.rolls = [] := by
    have n : denied x q.view q.rolls ≠ true := fun d =>
      h ((Bool.or_eq_true ..).mpr (.inr d))
    exact if_neg n
  constructor
  · intro h
    have n : failed q.a q.view q.rolls ≠ true := fun g => h (stoppedFirst q g)
    exact ⟨if_neg n,clear _ n⟩
  · intro h
    have ok : second q ≠ none := h
    have n : failed q.c q.view q.rolls ≠ true := by
      intro g
      apply ok
      simp [second,exclusive _ _ _ _ g]
    have p : repeated q ≠ true := by
      intro g
      have yes := ((repeated_iff ..).mp g).2.1
      cases e : second q with
      | none => exact ok e
      | some u =>
        obtain ⟨z,ys⟩ := u
        have got := (first_iff ..).mpr yes
        rw [noDouble _ _ _ e] at got
        contradiction
    have skip : (failed q.c q.view q.rolls || repeated q) ≠ true := fun g =>
      (Bool.or_eq_true .. |>.mp g).elim n p
    refine ⟨if_neg skip,?_⟩
    change requests q = []
    simp [requests,p,clear _ n]

end Dogma.Cession.SecondDisposition
