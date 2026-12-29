import Remedy
import Notice



set_option autoImplicit false
namespace Revision
open Life Life.Ledger Mixed

structure Input where
  story : Life.Model.Input
  evidence : Evidence := {}
  offsets : Notice.File := {}

inductive Error where
  | original (e : Life.Model.Error)
  | offset (why : Notice.Problem)
  | recovery (event : EventId) (why : Fault)
  deriving Repr

def marks (p : Life.Model.Rules) (e : Event) :=
  p.reimbursements.filter fun m => m.payment == e.id

def separate (p : Life.Model.Rules) (e : Event) : Bool :=
  (marks p e).any fun m => m.path.pool == .excess

def principalInput (i : Life.Model.Input) : Life.Model.Input :=
  {i with
    raw := {i.raw with events := i.raw.events.filter fun e => !separate i.rules e}
    rules := {i.rules with reimbursements :=
      i.rules.reimbursements.filter fun m => m.path.pool != .excess}}




def format (t : Terms) (p : Life.Model.Rules) (past : List Event) (e : Event) :
    Option Fault :=
  if e.debt != t.debt then some .wrongDebt
  else if !past.all (fun x => before x e) then some .badOrder
  else if !separate p e then none
  else if p.link.any (fun z => z.call == e.id) then some .wrongMark
  else match marks p e, e.fact with
    | [m], .paid payer dest whom _ =>
      if !past.any (fun x => x.id == m.source) then some .noSource
      else if payer == dest || dest == t.creditor || !Timeline.debtorRole t whom ||
        (if m.path == .refund then payer != t.creditor else payer != whom || dest != t.surety)
        then some .wrongPersons
      else none
    | _, _ => some .wrongMark

def structureCheck (t : Terms) (p : Life.Model.Rules) (past : List Event) :
    List Event → Option Error
  | [] => none
  | e :: es => match format t p past e with
    | some g => some (.recovery e.id g)
    | none => structureCheck t p (e :: past) es

abbrev Accounts := EventId → Account

structure Answer where
  principal : Life.Model.Answer
  evidence : Evidence
  events : List Event
  receipts : List Life.Model.Recourse
  accounts : Accounts


def capacity (a : Life.Model.Answer) (id : EventId) :=
  a.book.cost id .excess



def proposal (a : Life.Model.Answer) (d : Evidence) (id : EventId) :
    Except Fault (Option Path) :=
  match d.select id .excess with
  | none => .ok none
  | some path =>
    if path.pool != .excess then .error .incompatible
    else match a.book.lookup id, candidate a id path with
    | none, _ => .error .noSource
    | _, .error g => .error (.ineligible g)
    | some l, .ok _ =>
      let s := d.status l.event path
      if s == .supported then .ok (some path) else .error (.condition s)

def confirmed (a : Life.Model.Answer) (d : Evidence) (id : EventId) :=
  (proposal a d id).toOption.join

structure Payment where
  source : EventId
  path : Path
  amount : Money
  remaining : Money



def authorize (a : Life.Model.Answer) (d : Evidence) (p : Life.Model.Rules)
    (e : Event) : Except Fault Payment := do
  let [m] := marks p e | throw .wrongMark
  let .paid payer dest whom n := e.fact | throw .wrongMark
  let some l := a.book.lookup m.source | throw .noSource
  if !before l.event e then throw .badOrder
  let .paid _ _ forWhom _ := l.event.fact | throw .wrongMark
  let c ← (candidate a m.source m.path).mapError Fault.ineligible
  if c.debtor != payer || c.holder != dest || forWhom != whom then throw .wrongPersons
  let s := d.status l.event m.path
  if s != .supported then throw (.condition s)
  if (confirmed a d m.source).any (fun q => q != m.path) then throw .incompatible
  return ⟨m.source, m.path, n, c.due⟩

def applyPayment (a : Life.Model.Answer) (b : Accounts) (r : Payment) :
    Except Fault Accounts :=
  match (b r.source).post r.path r.amount (min r.remaining (capacity a r.source)) with
  | .error f => .error f
  | .ok v => .ok (fun j => if j = r.source then v else b j)

def settle (a : Life.Model.Answer) (d : Evidence) (p : Life.Model.Rules)
    (b : Accounts) : List Event → Except Error Accounts
  | [] => .ok b
  | e :: es =>
    match authorize a d p e with
    | .error f => .error (.recovery e.id f)
    | .ok r => match applyPayment a b r with
      | .error f => .error (.recovery e.id f)
      | .ok b' => settle a d p b' es

def returns (i : Input) := (visible i.story.raw).filter (separate i.story.rules)



def duplicate (seen : List EventId) : List Event → Option EventId
  | [] => none
  | x :: xs => if seen.contains x.id then some x.id else duplicate (x.id :: seen) xs

def validate (i : Input) :=
  if i.story.raw.events.any (separate i.story.rules) then
    match duplicate [] i.story.raw.events with
    | some bad => some (.recovery bad .duplicateId)
    | none => structureCheck i.story.raw.terms i.story.rules [] i.story.raw.events
  else none

def evaluate (i : Input) : Except Error Answer :=
  match validate i with
  | some err => .error err
  | none =>
    let j := principalInput i.story
    match Life.Model.evaluate j with
    | .error err => .error (.original err)
    | .ok a => match Notice.check j i.offsets with
      | .error f => .error (.offset f)
      | .ok () => match settle a i.evidence i.story.rules (fun _ => {}) (returns i) with
        | .error err => .error err
        | .ok b => .ok ⟨a, i.evidence, visible i.story.raw,
            (returns i).bind (marks i.story.rules), b⟩

def Answer.choice (a : Answer) (i : EventId) :=
  (a.accounts i).chosen <|> confirmed a.principal a.evidence i

def result (c : Claim) (s : E.Status) (choice : Option Path)
    (day : Day) (term : Option (E.Dated E.Term)) : E.Finding :=
  if s != .supported then .conditional c s
  else if choice != some c.path then .alternative c
  else .title c (E.enforce (.evening day) (E.readAt (.evening day) term) c)



def Answer.review (a : Answer) (id : EventId) (path : Path) : E.Finding :=
  let z := a.principal
  if path.pool == .credited then
    E.assess a.evidence.facts (.evening z.h.asOf) a.evidence.select z.rules z.book id path
  else match candidate z id path with
    | .error g => .gap g
    | .ok c => match z.book.lookup id with
      | none => .gap .noSource
      | some l =>
        if (a.choice id).any (fun p => p != path) then .gap .incompatible
        else result {c with recovered := c.recovered + (a.accounts id).paid}
          (a.evidence.status l.event path) (a.choice id) z.h.asOf
          (a.evidence.facts.maturity id path)

def Answer.remedies (a : Answer) (id : EventId) :=
  (a.review id .refund, a.review id .repeatRegress)

def ask (i : Input) (id : EventId) (path : Path) : Except Error E.Finding :=
  (evaluate i).map fun a => a.review id path



structure Explanation where
  source : Option Event
  request : Path
  grounds : Option E.Grounds
  awareness : Option Awareness
  status : Option E.Status
  proposed : Option Path
  problem : Option Fault
  chosen : Option Path
  finding : E.Finding
  deriving Repr, DecidableEq

def Answer.explain (a : Answer) (id : EventId) (q : Path) : Explanation :=
  let src := (a.principal.book.lookup id).map Line.event
  let d := a.evidence
  let atSource := fun (e : Event) => E.Cut.throughRow e.day e.order
  let extra := q.pool == .excess
  let problem := if extra then
      match proposal a.principal d id with | .error f => some f | _ => none
    else none
  { source := src, request := q
    grounds := src.bind fun e => E.readAt (atSource e) (d.facts.grounds id)
    awareness := src.bind fun e => E.readAt (atSource e) (d.awareness id)
    status := src.map fun e => d.status e q
    proposed := d.select id q.pool, problem := problem
    chosen := if extra then a.choice id else d.select id q.pool
    finding := a.review id q }

def explain (i : Input) (id : EventId) (q : Path) :=
  (evaluate i).map fun a => a.explain id q

end Revision
