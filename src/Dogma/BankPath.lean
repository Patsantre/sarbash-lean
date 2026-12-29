import Dogma.BankPosting



set_option autoImplicit false
namespace Dogma.Venue.Bank.Path

structure Order where
  debt : Bond
  destination : Service
  amount : Nat
  transitBanks : List Key
  deriving Repr, DecidableEq

structure Row where
  instruction : Item Order
  currency : Key
  entry : Posting
  deriving Repr, DecidableEq

def linked (o : Item Order) (r : Item Row) :=
  let p := r.what.entry
  let b := o.what.debt
  r.deal==o.deal && r.uid != o.uid && o.time.earlier r.time && r.what.instruction==o &&
    b.object==.money r.what.currency && p.claim==b.key && p.payer==b.debtor &&
    p.beneficiary==b.creditor && p.amount==o.what.amount &&
    (p.toBank==o.what.destination.institution || decide (p.toBank∈o.what.transitBanks))

def Records (o : Item Order) (r : Item Row) :=
  let p := r.what.entry
  let b := o.what.debt
  r.deal=o.deal ∧ r.uid≠o.uid ∧ o.time.earlier r.time=true ∧ r.what.instruction=o ∧
    b.object=.money r.what.currency ∧ p.claim=b.key ∧ p.payer=b.debtor ∧
    p.beneficiary=b.creditor ∧ p.amount=o.what.amount ∧
    (p.toBank=o.what.destination.institution ∨ p.toBank∈o.what.transitBanks)

theorem records (o r) : linked o r=true ↔ Records o r := by
  simp [linked,Records,and_assoc]

structure File where
  c : Case
  order : Item Order
  closedThrough : Option Moment
  rows : List (Item Row)
  deriving Repr, DecidableEq

def atDate (f : File) (t : Moment) := f.rows.filter (fun r => r.time.through t)
def sound (f : File) (t : Moment) :=
  let b := f.order.what.destination
  let a := f.c.claim
  f.closedThrough.any t.through && f.order.deal==a.deal && f.order.what.debt==a &&
    f.c.born.through f.order.time && f.order.time.through t &&
    0<f.order.what.amount && f.order.what.amount≤a.units &&
    fitting f.c b && b.chosenBy==a.creditor && b.chosenBy != a.debtor &&
    Trace.ordered (atDate f t) && (atDate f t).all (linked f.order)

theorem valid (f t) : sound f t=true ↔
    (∃ d,f.closedThrough=some d ∧ t.through d=true) ∧
    f.order.deal=f.c.claim.deal ∧ f.order.what.debt=f.c.claim ∧
    f.c.born.through f.order.time=true ∧ f.order.time.through t=true ∧
    0<f.order.what.amount ∧ f.order.what.amount≤f.c.claim.units ∧
    Match f.c f.order.what.destination ∧
    f.order.what.destination.chosenBy=f.c.claim.creditor ∧
    f.order.what.destination.chosenBy≠f.c.claim.debtor ∧
    Trace.Admissible (atDate f t) ∧ ∀ r∈atDate f t, Records f.order r := by
  cases h : f.closedThrough <;>
    simp [sound,h,Option.any,Trace.ordered_iff,List.all_eq_true,matches_iff,records,and_assoc]

inductive Stage where
  | transit
  | institution (bank : Item Row)
  | customer (bank client : Item Row)
  deriving Repr, DecidableEq

def here (b : Service) (r : Item Row) := r.what.entry.toBank==b.institution
def isBank (b : Service) (r : Item Row) :=
  here b r && r.what.entry.toAccount==b.bankAccount
def isClient (b : Service) (r : Item Row) :=
  here b r && r.what.entry.toAccount==b.clientAccount

def read (b : Service) : List (Item Row) → Option Stage
  | [] => some .transit
  | r::xs =>
    if here b r then
      if isBank b r then
        match xs with
        | [] => some (.institution r)
        | [s] => if isClient b s then some (.customer r s) else none
        | _ => none
      else none
    else read b xs

inductive Chain (b : Service) : List (Item Row) → Stage → Prop
  | empty : Chain b [] .transit
  | bank (r) (h : isBank b r=true) : Chain b [r] (.institution r)
  | client (r s) (h : isBank b r=true) (g : isClient b s=true) :
      Chain b [r,s] (.customer r s)
  | via (r xs z) (other : here b r=false) (tail : Chain b xs z) : Chain b (r::xs) z

theorem chain (b xs z) : read b xs=some z ↔ Chain b xs z := by
  constructor
  · induction xs with
    | nil => intro h; cases h; exact .empty
    | cons r xs ih =>
      rw [read]
      cases a : here b r
      · exact fun h => .via _ _ _ a (ih h)
      · simp only [if_true]
        cases k : isBank b r
        · intro h; cases h
        · simp only [if_true]
          cases xs with
          | nil => intro h; cases h; exact .bank _ k
          | cons s ys =>
            cases ys
            · simp only
              cases q : isClient b s
              · intro h;cases h
              · intro h;cases h; exact .client _ _ k q
            · intro h;cases h
  · intro h
    induction h with
    | empty => rfl
    | bank r k => simp [read,((Bool.and_eq_true ..).mp k).1,k]
    | client r s k p => simp [read,((Bool.and_eq_true ..).mp k).1,k,p]
    | via r xs z a _ ih => simp [read,a,ih]

def inspect (f : File) (t : Moment) :=
  if sound f t then read f.order.what.destination (atDate f t) else none

theorem ledger (f t z) : inspect f t=some z ↔
    sound f t=true ∧ Chain f.order.what.destination (atDate f t) z := by
  cases k : sound f t <;> simp [inspect,k,chain]
end Dogma.Venue.Bank.Path
