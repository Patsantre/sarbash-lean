import Safety
import FollowUp



set_option autoImplicit false
namespace Revision.DerivedReturn
open Life Life.Ledger Mixed



structure Payout where
  id : EventId
  debt : DebtId
  day : Day
  order : Nat
  source : EventId
  settledBy : EventId
  payer : Person
  payee : Person
  amount : Money
  deriving Repr, DecidableEq


def Payout.event (r : Payout) : Event :=
  ⟨r.id, r.debt, r.day, r.order, .paid r.payer r.payee r.payee r.amount⟩

inductive Fault where
  | wrongDebt | duplicateId | badOrder | wrongPersons | legacyMark
  | noRepeat | noReceipt | incomplete (face received : Money)
  | wrongReceipt | zero | aboveLimit (available : Money)
  deriving Repr, DecidableEq

structure Problem where
  id : EventId
  source : EventId
  why : Fault
  deriving Repr, DecidableEq

inductive Error where
  | primary (reason : Revision.Error)
  | format (reason : Problem)
  | payment (reason : Problem)
  deriving Repr

def observed (day : Day) (rs : List Payout) : List Payout :=
  rs.filter fun r => decide (r.day ≤ day)



def slot (i : Input) (past : List Payout) (r : Payout) : Option Fault :=
  let t := i.story.raw.terms
  let es := i.story.raw.events
  if r.debt ≠ t.debt then some .wrongDebt
  else if es.any (fun x => x.id == r.id) || past.any (fun x => x.id == r.id) then
    some .duplicateId
  else if !(es.all fun e => before e r.event || before r.event e) ||
      !(past.all fun x => before x.event r.event) then some .badOrder
  else if r.payer ≠ t.creditor ∨ Timeline.debtorRole t r.payee ≠ true then some .wrongPersons
  else if i.story.rules.reimbursements.any (fun m => m.payment == r.id || m.source == r.id) ||
      i.story.rules.link.any (fun l => l.call == r.id || l.policy == r.id ||
        l.primary == some r.id) then some .legacyMark
  else none

def checkRows (test : List Payout → Payout → Option Fault)
    (past : List Payout) : List Payout → Option Problem
  | [] => none
  | r :: rs => match test past r with
    | some f => some ⟨r.id,r.source,f⟩
    | none => checkRows test (past ++ [r]) rs

def amount (e : Event) : Money :=
  match e.fact with | .paid _ _ _ n => n | _ => 0

def received : List Event → Money
  | [] => 0
  | e :: es => amount e + received es

def linked (p : Model.Rules) (j : EventId) (q : Path) (e : Event) : Bool :=
  match marks p e with
  | [m] => decide (m.source = j ∧ m.path = q)
  | _ => false



def payments (p : Model.Rules) (es : List Event) (j : EventId) (q : Path) :=
  (es.filter (separate p)).filter (linked p j q)



structure Ground where
  expense : Event
  debtor : Person
  face : Money
  receipts : List Event
  closing : Event
  deriving Repr, DecidableEq



def ground (t : Terms) (p : Model.Rules) (es : List Event) (j : EventId) :
    Except Fault Ground :=
  match es.filter (fun x => x.id == j) with
  | [s] =>
    match s.fact with
    | .paid x y w n =>
      if x ≠ t.surety ∨ y ≠ t.creditor ∨ Timeline.debtorRole t w ≠ true ∨ n = 0
      then .error .noRepeat
      else
        let rs := payments p es j .repeatRegress
        match rs.getLast? with
        | none => .error .noReceipt
        | some e =>
          if received rs = n then .ok ⟨s,w,n,rs,e⟩
          else .error (.incomplete n (received rs))
    | _ => .error .noRepeat
  | _ => .error .noRepeat

def spent (j : EventId) : List Payout → Money
  | [] => 0
  | r :: rs => (if r.source = j then r.amount else 0) + spent j rs

def prior (es : List Event) (r : Payout) : List Event :=
  es.filter fun e => before e r.event



def permit (t : Terms) (p : Model.Rules) (es : List Event)
    (past : List Payout) (r : Payout) : Option Fault :=
  match ground t p (prior es r) r.source with
  | .error f => some f
  | .ok g =>
    if r.settledBy ≠ g.closing.id then some .wrongReceipt
    else if r.payee ≠ g.debtor then some .wrongPersons
    else if r.amount = 0 then some .zero
    else if spent r.source past + r.amount > g.face
      then some (.aboveLimit (g.face - spent r.source past))
    else none

structure Report where
  primary : Answer
  terms : Terms
  rules : Model.Rules
  posted : List Payout


def weave (es : List Event) : List Payout → List Event
  | [] => es
  | r :: rs =>
    let earlier := fun e => before e r.event
    es.takeWhile earlier ++ r.event :: weave (es.dropWhile earlier) rs

def Report.history (z : Report) := weave z.primary.events z.posted

structure Balance where
  regress : E.Finding
  toSurety : List Event
  dueToSurety : Option Money
  basis : Except Fault Ground
  toDebtor : List Payout
  returned : Money
  dueToDebtor : Option Money
  deriving Repr

def Report.balance (z : Report) (j : EventId) : Balance :=
  let es := z.primary.events
  let f := z.primary.review j .repeatRegress
  let g := ground z.terms z.rules es j
  let n := spent j z.posted
  ⟨f, payments z.rules es j .repeatRegress,
   (match f with | .title c _ => some c.due | _ => none),
   g, z.posted.filter (fun r => r.source == j), n, g.toOption.map (fun b => b.face - n)⟩



def attach (i : Input) (a : Answer) (_run : Revision.evaluate i = .ok a)
    (xs : List Payout) : Except Error Report :=
  match checkRows (slot i) [] xs with
  | some err => .error (.format err)
  | none =>
    let rs := observed i.story.raw.asOf xs
    match checkRows (permit i.story.raw.terms i.story.rules a.events) [] rs with
    | some err => .error (.payment err)
    | none => .ok ⟨a,i.story.raw.terms,i.story.rules,rs⟩

def evaluate (i : Input) (xs : List Payout) : Except Error Report :=
  match h : Revision.evaluate i with
  | .error err => .error (.primary err)
  | .ok a => attach i a h xs

end Revision.DerivedReturn
