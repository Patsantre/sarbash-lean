import Dogma.BatchProtection



set_option autoImplicit false
namespace Dogma.Exchange.Batch

inductive Barrier where | accepted | handed | tender | synchronous | extendedSync
  deriving Repr, DecidableEq
structure Rule where
  special : Option Bool := none
  agreed : Option Bool := none

  offerStarts : Bool := false
  deriving Repr, DecidableEq


def exempt (r : Rule) := (r.special.orElse (fun _ => r.agreed)).getD false

theorem exempt_iff (r : Rule) : exempt r = true ↔
    r.special = some true ∨ r.special = none ∧ r.agreed = some true := by
  cases r with
  | mk a b c =>
    cases a with
    | some x => cases x <;> simp [exempt,Option.orElse]
    | none => cases b with
      | none => cases c <;> decide
      | some y => cases c <;> cases y <;> decide

structure EvidenceAtTrial where

  pending : Option (Item Delivery) := none
  physicallyTransferred : Bool := false
  reciprocalJudgment : Bool := false
  synchronized : Bool := false
  deriving Repr, DecidableEq




def offerable (o : Order) (xs : Entries) (x : Item Delivery) :=
  (o.cash.direct x && (o.divisiblePrice || x.what.units==o.cash.units)) ||
    Instalments.mustTake (policy o) (unpaid o.lot xs x) x

theorem offerable_iff (o xs x) :
    offerable o xs x = true ↔
      Qualifies o.cash x ∧ (o.divisiblePrice=true ∨ x.what.units=o.cash.units) ∨
      ∃ k, Received o.lot x.time (prior xs x) k ∧
        Instalments.Due (policy o) {o.lot with units:=o.lot.units-k} x := by
  simp [offerable,direct_iff,Instalments.must_iff,← received_iff,unpaid]

def additional (v : Barrier) (o : Order) (b : Bond) (xs : Entries) (t : Moment) (e : EvidenceAtTrial) :=
  match e.pending with
  | some x =>
      if b.direct x && offerable o xs x && x.time.through t && withinDay o (x::xs) t &&
          (seen xs t).all (fun a => a.uid != x.uid && a.time != x.time) &&
          decide (volume b t xs + x.what.units ≤ b.units) &&
          (v == Barrier.tender || (v == Barrier.handed && e.physicallyTransferred)) then x.what.units else 0
  | none => 0

theorem unusable (v o b xs t e x) (a : e.pending=some x) (no : offerable o xs x=false) :
    additional v o b xs t e = 0 := by simp [additional,a,no]

theorem overDay (v o b xs t e x) (p : e.pending=some x) (no : withinDay o (x::xs) t = false) :
    additional v o b xs t e = 0 := by simp [additional,p,no]

theorem author (o : Order) (b : Bond) (xs : Entries) (t : Moment) (e : EvidenceAtTrial) :
    additional .accepted o b xs t e = 0 := by
  unfold additional
  cases e.pending <;> simp

def simultaneous (v : Barrier) (e : EvidenceAtTrial) :=
  v == .synchronous && e.reciprocalJudgment && e.synchronized

inductive Side where | seller | buyer
  deriving Repr, DecidableEq
def sued (o : Order) : Side → Bond
  | .seller => o.cash
  | .buyer => o.lot

def input (o : Order) (s : Side) (z : Totals) (t : Moment) :=
  match s with
  | .seller => mature o z t
  | .buyer => o.due.earlier t && (o.sequence != .advance ||
      (decide (0 < z.paid) && (!o.awaitWhole || z.paid == o.cash.units)))

theorem payFirst (o : Order) (z : Totals) (t : Moment) (seq : o.sequence=.advance) :
    input o .buyer z t = true ↔ o.due.earlier t=true ∧ 0<z.paid ∧
      (o.awaitWhole=false ∨ z.paid=o.cash.units) := by
  simp [input,seq,and_assoc]

def initialCash (v : Barrier) (o : Order) (r : Rule) (xs : Entries) (z : Totals) (t : Moment)
    (e : EvidenceAtTrial) :=
  z.paid + (if r.offerStarts && !o.awaitWhole then additional v o o.cash xs t e else 0)

def readyFor (v : Barrier) (o : Order) (r : Rule) (s : Side) (xs : Entries) (z : Totals)
    (t : Moment) (e : EvidenceAtTrial) :=
  input o s {z with paid:=initialCash v o r xs z t e} t

theorem prepayment_iff (v) (o : Order) (r xs z t e) (w : o.sequence=.advance) :
    readyFor v o r .buyer xs z t e=true ↔
      o.due.earlier t=true ∧ 0<initialCash v o r xs z t e ∧
      (o.awaitWhole=false ∨ z.paid=o.cash.units) := by
  cases q : o.awaitWhole <;> simp [readyFor,payFirst _ _ _ w,q,initialCash]

theorem basedOnAcceptance (o r s xs z t e) :
    readyFor .accepted o r s xs z t e=input o s z t := by
  simp [readyFor,initialCash,author]

def sufficient (v : Barrier) (o : Order) (s : Side) (xs : Entries) (z : Totals) (t : Moment)
    (e : EvidenceAtTrial) (n : Nat) :=
  match s with
  | .seller => decide (z.paid + n ≤ (z.taken + additional v o o.lot xs t e) * o.unitPrice)
  | .buyer => decide ((z.taken+n) * o.unitPrice ≤ z.paid + additional v o o.cash xs t e)

def firstOwed (o : Order) (s : Side) :=
  (s==Side.seller && o.sequence==Sequence.advance) ||
    (s==Side.buyer && o.sequence != Sequence.advance)

def outstanding (o : Order) (t : Moment) (e : EvidenceAtTrial) :=
  e.pending.any fun x => x.time.through t && offerable o [] x && withinDay o [x] t &&
    decide (x.what.units ≤ (if o.cash.direct x then o.cash.units else o.lot.units))

theorem outstanding_iff (o t e) : outstanding o t e=true ↔
    ∃ x, e.pending=some x ∧ x.time.through t=true ∧ offerable o [] x=true ∧ withinDay o [x] t=true ∧
      x.what.units ≤ (if o.cash.direct x then o.cash.units else o.lot.units) := by
  cases h : e.pending <;> simp [outstanding,h,Option.any,and_assoc]



def jointJudgment (v : Barrier) (o : Order) (s : Side) (z : Totals) (t : Moment)
    (e : EvidenceAtTrial) (n : Nat) :=
  e.reciprocalJudgment && e.synchronized &&
    (v==Barrier.extendedSync || (v==Barrier.synchronous && firstOwed o s && z.taken==0 &&
      z.paid==0 && n==(sued o s).units && !outstanding o t e))

def PairedRelief (v : Barrier) (o : Order) (s : Side) (z : Totals) (t : Moment)
    (e : EvidenceAtTrial) (n : Nat) :=
  e.reciprocalJudgment=true ∧ e.synchronized=true ∧
    (v=.extendedSync ∨ v=.synchronous ∧
      (s=.seller ∧ o.sequence=.advance ∨ s=.buyer ∧ o.sequence≠.advance) ∧
      z.taken=0 ∧ z.paid=0 ∧ n=(sued o s).units ∧ outstanding o t e=false)

theorem joint_iff (v o s z t e n) :
    jointJudgment v o s z t e n=true ↔ PairedRelief v o s z t e n := by
  simp [jointJudgment,PairedRelief,firstOwed,and_assoc]

def filterClaim (v : Barrier) (o : Order) (s : Side) (r : Rule) (xs : Entries)
    (z : Totals) (t : Moment) (e : EvidenceAtTrial) (n : Nat) :=
  exempt r || jointJudgment v o s z t e n || sufficient v o s xs z t e n

theorem basis (v : Barrier) (o : Order) (s : Side) (r : Rule) (xs : Entries)
    (z : Totals) (t : Moment) (e : EvidenceAtTrial) (n : Nat) :
    filterClaim v o s r xs z t e n = true ↔
     (r.special = some true ∨ r.special = none ∧ r.agreed = some true) ∨
     PairedRelief v o s z t e n ∨
       sufficient v o s xs z t e n = true := by
  simp [filterClaim,exempt_iff,joint_iff,or_assoc,and_assoc]

theorem author_rule (o : Order) (xs : Entries) (z : Totals) (t : Moment)
    (e : EvidenceAtTrial) (n : Nat) :
    (filterClaim .accepted o .seller {} xs z t e n = true ↔ z.paid + n ≤ acceptedValue o z) ∧
    (filterClaim .accepted o .buyer {} xs z t e n = true ↔ (z.taken+n) * o.unitPrice ≤ z.paid) := by
  simp [basis,sufficient,author,acceptedValue,PairedRelief]

structure Claim where
  side : Side
  fromPerson : Person
  against : Person
  key : Key
  deal : Deal
  amount : Nat
  deriving Repr, DecidableEq

def allowedClaim (o : Order) (x : Claim) :=
  let b := sued o x.side
  b.deal == x.deal && b.key == x.key && b.creditor == x.fromPerson && b.debtor == x.against

inductive Answer where
  | pass | amount | insufficient | suspension | early | wrongParty
  deriving Repr, DecidableEq

def decideClaim (v : Barrier) (o : Order) (r : Rule) (xs : Entries)
    (z : Totals) (t : Moment) (e : EvidenceAtTrial) (x : Claim) (held : Nat) :=
  let b := sued o x.side
  let available := b.units - volume b t xs
  if !allowedClaim o x then Answer.wrongParty
  else if x.amount = 0 ∨ available < x.amount then .amount
  else if !readyFor v o r x.side xs z t e then .early
  else if available - held < x.amount then .suspension
  else if filterClaim v o x.side r xs z t e x.amount then .pass else .insufficient

def Passes (v : Barrier) (o : Order) (r : Rule) (xs : Entries)
    (z : Totals) (t : Moment) (e : EvidenceAtTrial) (x : Claim) (held : Nat) :=
  let b := sued o x.side
  b.deal = x.deal ∧ b.key = x.key ∧ b.creditor = x.fromPerson ∧ b.debtor = x.against ∧
    0 < x.amount ∧ readyFor v o r x.side xs z t e = true ∧
    volume b t xs + held + x.amount ≤ b.units ∧ filterClaim v o x.side r xs z t e x.amount = true

theorem pass_iff (v : Barrier) (o : Order) (r : Rule) (xs : Entries)
    (z : Totals) (t : Moment) (e : EvidenceAtTrial) (x : Claim) (held : Nat) :
    decideClaim v o r xs z t e x held = .pass ↔ Passes v o r xs z t e x held := by
  have addr : allowedClaim o x = true ↔
      (sued o x.side).deal = x.deal ∧ (sued o x.side).key = x.key ∧
      (sued o x.side).creditor = x.fromPerson ∧ (sued o x.side).debtor = x.against := by
    simp [allowedClaim,and_assoc]
  have w : Passes v o r xs z t e x held ↔ allowedClaim o x = true ∧ 0 < x.amount ∧
      readyFor v o r x.side xs z t e = true ∧ volume (sued o x.side) t xs + held + x.amount ≤ (sued o x.side).units ∧
      filterClaim v o x.side r xs z t e x.amount = true := by simp [Passes,addr,and_assoc]
  rw [w]
  unfold decideClaim
  cases allowedClaim o x <;> cases readyFor v o r x.side xs z t e <;>
    cases filterClaim v o x.side r xs z t e x.amount <;> simp <;>
    repeat' first | split | simp | omega | contradiction

end Dogma.Exchange.Batch
