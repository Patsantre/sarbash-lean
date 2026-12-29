import Story




set_option autoImplicit false
namespace Life.Transfer

inductive ReleaseRule where
  | establishedUnlessDeclined
  | unsettled
  deriving Repr, DecidableEq

inductive AfterRefusal where
  | cautious | residual
  deriving Repr, DecidableEq

inductive Wording where
  | contextual | inclusive
  deriving Repr, DecidableEq

inductive Priority where
  | unresolved | releaseFirst | subsidiaryFirst
  deriving Repr, DecidableEq

structure Premises where
  completeThrough : Option Day
  release : ReleaseRule
  afterRefusal : AfterRefusal
  wording : Wording := .contextual
  priority : Priority := .unresolved
  contractualConsent : Bool
  deriving Repr, DecidableEq

def Premises.complete (p : Premises) (d : Day) : Bool :=
  match p.completeThrough with
  | none => false
  | some last => d <= last



structure Mark where
  id : EventId
  day : Day
  order : Nat
  deriving Repr, DecidableEq

def mark (x : Event) : Mark := ⟨x.id, x.day, x.order⟩

def Mark.precedes (x y : Mark) : Bool :=
  x.day < y.day || (x.day == y.day && x.order < y.order)

structure Pact where
  src : Mark
  route : Route
  subsidiary : Bool
  offered : Bool
  deriving Repr, DecidableEq

structure Dispatch where
  src : Mark
  agreement : EventId
  recipient : Person
  deriving Repr, DecidableEq

structure Receipt where
  src : Mark
  dispatch : EventId
  deriving Repr, DecidableEq

structure Decline where
  src : Mark
  agreement : EventId
  effective : Bool
  deriving Repr, DecidableEq

def openingOf (x : Event) : Option Mark := match x.fact with
  | .opened => some (mark x)
  | _ => none

def consentOf (x : Event) : Option Mark := match x.fact with
  | .creditorConsent => some (mark x)
  | _ => none

def pactOf (x : Event) : Option Pact := match x.fact with
  | .agreed r s o => some ⟨mark x, r, s, o⟩
  | _ => none

def dispatchOf (x : Event) : Option Dispatch := match x.fact with
  | .noticeSent a i => some ⟨mark x, a, i⟩
  | _ => none

def receiptOf (x : Event) : Option Receipt := match x.fact with
  | .noticeReceived d => some ⟨mark x, d⟩
  | _ => none

def declineOf (x : Event) : Option Decline := match x.fact with
  | .releaseDeclined a v => some ⟨mark x, a, v⟩
  | _ => none

structure Evidence where
  openings : List Mark
  consents : List Mark
  pacts : List Pact
  dispatches : List Dispatch
  receipts : List Receipt
  declines : List Decline
  deriving Repr, DecidableEq

def collect (xs : List Event) : Evidence :=
  ⟨xs.filterMap openingOf, xs.filterMap consentOf, xs.filterMap pactOf,
   xs.filterMap dispatchOf, xs.filterMap receiptOf, xs.filterMap declineOf⟩

def Evidence.sentTo (e : Evidence) (person : Person) :=
  e.dispatches.filter (fun d => d.recipient == person)

def Evidence.receivedBy (e : Evidence) (person : Person) :=
  e.receipts.filter (fun r => (e.sentTo person).any (fun d => d.src.id == r.dispatch))

def Evidence.delivery (e : Evidence) (a : Pact) (person : Person) :=
  e.receipts.filter (fun r => (e.sentTo person).any (fun d =>
    d.agreement == a.src.id && a.src.precedes d.src &&
    d.src.id == r.dispatch && d.src.precedes r.src))

def Evidence.refusedFor (e : Evidence) (a : Pact) : Bool :=
  a.offered && e.declines.any (fun d =>
    d.agreement == a.src.id && a.src.precedes d.src && d.effective)



structure Parties where
  first : Person
  incoming : Person
  deriving Repr, DecidableEq

def Pact.parties (a : Pact) (t : Terms) : Parties :=
  ⟨match a.route with
    | .originalAndIncoming => t.original
    | .creditorAndIncoming => t.creditor, t.incoming⟩



inductive Fault where
  | roles
  | missingOpening (id : EventId)
  | beforeOpening (id : EventId)
  | secondOpening (id : EventId)
  | secondConsent (id : EventId)
  | secondPact (id : EventId)
  | ordinaryDepartures (id : EventId)
  | badRecipient (id : EventId)
  | wrongPact (id target : EventId)
  | wrongDispatch (id target : EventId)
  | secondDispatch (id : EventId)
  | secondReceipt (id : EventId)
  | absentRelease (id : EventId)
  | secondDecline (id : EventId)
  deriving Repr, DecidableEq

def Evidence.checkMark (e : Evidence) (m : Mark) : Option Fault :=
  match e.openings.head? with
  | none => some (.missingOpening m.id)
  | some o => if o.precedes m then none else some (.beforeOpening m.id)

def Evidence.checkPact (e : Evidence) (a : Pact) : Option Fault :=
  if a.route == .originalAndIncoming && (a.subsidiary || a.offered)
  then some (.ordinaryDepartures a.src.id)
  else e.checkMark a.src

def Evidence.link (e : Evidence) (m : Mark) (target : EventId) : Bool :=
  e.pacts.any (fun a => a.src.id == target && a.src.precedes m)

def Evidence.checkDispatch (e : Evidence) (t : Terms) (d : Dispatch) : Option Fault :=
  if !(e.link d.src d.agreement) then some (.wrongPact d.src.id d.agreement)
  else if [t.creditor,t.surety,t.original,t.incoming].contains d.recipient then none
  else some (.badRecipient d.src.id)

def Evidence.checkReceipt (e : Evidence) (r : Receipt) : Option Fault :=
  if e.dispatches.any (fun d => d.src.id == r.dispatch && d.src.precedes r.src)
  then none else some (.wrongDispatch r.src.id r.dispatch)

def Evidence.checkDecline (e : Evidence) (d : Decline) : Option Fault :=
  if !(e.link d.src d.agreement) then some (.wrongPact d.src.id d.agreement)
  else if e.pacts.any (fun a => a.route == .creditorAndIncoming && a.offered)
  then none else some (.absentRelease d.src.id)

def distinctRoles (t : Terms) : Bool :=
  t.creditor != t.original && t.creditor != t.incoming && t.creditor != t.surety &&
  t.original != t.incoming && t.original != t.surety && t.incoming != t.surety

def Evidence.error? (e : Evidence) (t : Terms) : Option Fault :=
  if !distinctRoles t then some .roles else
  (e.openings.get? 1).map (fun m => Fault.secondOpening m.id) <|>
  (e.consents.get? 1).map (fun m => Fault.secondConsent m.id) <|>
  (e.pacts.get? 1).map (fun a => Fault.secondPact a.src.id) <|>
  (e.declines.get? 1).map (fun d => Fault.secondDecline d.src.id) <|>
  ((e.sentTo t.creditor).get? 1).map (fun d => Fault.secondDispatch d.src.id) <|>
  ((e.receivedBy t.creditor).get? 1).map (fun r => Fault.secondReceipt r.src.id) <|>
  e.consents.findSome? e.checkMark <|>
  e.pacts.findSome? e.checkPact <|>
  e.dispatches.findSome? (e.checkDispatch t) <|>
  e.receipts.findSome? e.checkReceipt <|>
  e.declines.findSome? e.checkDecline



structure Will where
  incoming : Bool
  creditor : Bool
  original : Bool
  special : Bool
  deriving Repr, DecidableEq

def Evidence.will (e : Evidence) (t : Terms) : Will :=
  match e.pacts.head? with
  | none => ⟨false, !e.consents.isEmpty, false, false⟩
  | some a =>
    let byCreditor := a.route == .creditorAndIncoming
    ⟨true, byCreditor || !e.consents.isEmpty, a.route == .originalAndIncoming,
      t.business && byCreditor⟩

def Will.check (w : Will) : Bool × Bool :=
  let assents := w.incoming && w.creditor
  (assents && (w.original || w.special), assents && w.original)

def Evidence.prior (e : Evidence) (a : Pact) : Bool :=
  e.consents.any (fun c => c.precedes a.src)

def moment (prior agreement receipt : Bool) : Bool × Bool :=
  let signed := prior && agreement
  (signed && receipt, signed)

def Evidence.timing (e : Evidence) (t : Terms) : Bool × Bool :=
  match e.pacts.head? with
  | none => moment false false false
  | some a => moment (e.prior a) (a.route == .originalAndIncoming)
      (!(e.delivery a t.creditor).isEmpty)



structure Clauses where
  subsidiary : Bool
  offered : Bool
  refused : Bool
  deriving Repr, DecidableEq

def Evidence.clauses (e : Evidence) (a : Pact) : Clauses :=
  ⟨a.subsidiary, a.offered, e.refusedFor a⟩

namespace Clauses
def allowed (c : Clauses) : Bool := !c.refused || c.offered
def effective (c : Clauses) : Bool := c.offered && !c.refused
def blocked (c : Clauses) : Bool := c.subsidiary && c.effective
def contextual (c : Clauses) : Bool := !(c.subsidiary || c.effective)
def printed (c : Clauses) : Bool := !c.subsidiary || !c.effective
def residual (c : Clauses) : Bool := (!c.offered || c.refused) && !c.subsidiary
def cautious (c : Clauses) : Bool := !c.offered && !c.subsidiary

def narrow (c : Clauses) : Option Bool :=
  if c.blocked || c.contextual != c.printed then none else some c.contextual

def enlarged (c : Clauses) : Option Bool :=
  if c.allowed && c.residual == c.cautious then c.narrow else none
end Clauses

inductive Mode where
  | solidary
  | subsidiary
  | released
  | retained
  | priorityOpen
  | releaseOpen
  | printedVsRelease
  | printedVsSub
  deriving Repr, DecidableEq

def resolve (p : Premises) (c : Clauses) : Mode :=
  if c.effective && p.release == .unsettled then .releaseOpen
  else if c.blocked then
    match p.priority with
    | .unresolved => .priorityOpen
    | .releaseFirst => .released
    | .subsidiaryFirst => .subsidiary
  else if c.effective then
    if p.wording == .inclusive then .printedVsRelease else .released
  else if c.subsidiary then
    if p.wording == .inclusive then .printedVsSub else .subsidiary
  else if c.refused && p.afterRefusal == .cautious then .retained
  else .solidary



inductive Phase where
  | invalid (why : Fault)
  | incomplete
  | premature
  | noAgreement
  | noConsent
  | laterConsent
  | consentOpen
  | waitingDispatch
  | waitingReceipt
  | replacement
  | outsideBusiness
  | acceptance (clauses : Clauses)
  deriving Repr, DecidableEq

def ordinary (t : Terms) (p : Premises) (e : Evidence) (a : Pact) : Phase :=
  if e.consents.isEmpty then .noConsent
  else if !e.prior a then .laterConsent
  else if !p.contractualConsent then .consentOpen
  else if (e.sentTo t.creditor).isEmpty then .waitingDispatch
  else if (e.delivery a t.creditor).isEmpty then .waitingReceipt
  else .replacement

def classify (t : Terms) (p : Premises) (e : Evidence) : Phase :=
  if e.openings.isEmpty then .premature else
  match e.pacts.head? with
  | none => .noAgreement
  | some a =>
    match a.route with
    | .originalAndIncoming => ordinary t p e a
    | .creditorAndIncoming =>
      if t.business then .acceptance (e.clauses a)
      else .outsideBusiness

structure Result where
  terms : Terms
  asOf : Day
  premises : Premises
  evidence : Evidence
  deriving Repr, DecidableEq

def evaluate (h : History) (p : Premises) : Result :=
  ⟨h.terms, h.asOf, p, collect (visible h)⟩

namespace Result

def phase (r : Result) : Phase :=
  match r.evidence.error? r.terms with
  | some f => .invalid f
  | none => if r.premises.complete r.asOf then classify r.terms r.premises r.evidence
            else .incomplete

def parties? (r : Result) : Option Parties :=
  r.evidence.pacts.head?.map (fun a => a.parties r.terms)

def will? (r : Result) : Option Will :=
  match r.phase with
  | .invalid _ | .incomplete | .premature => none
  | _ => some (r.evidence.will r.terms)

def moment? (r : Result) : Option (Bool × Bool) :=
  match r.phase with
  | .waitingDispatch | .waitingReceipt | .replacement =>
      some (r.evidence.timing r.terms)
  | _ => none

def mode? (r : Result) : Option Mode :=
  match r.phase with
  | .acceptance c => some (resolve r.premises c)
  | _ => none


def comparison? (r : Result) : Option Clauses :=
  match r.phase with
  | .acceptance c =>
      if c.allowed && resolve r.premises c != .releaseOpen then some c else none
  | _ => none

def active (r : Result) : Option Bool :=
  match r.phase with
  | .invalid _ | .incomplete | .laterConsent | .consentOpen => none
  | .replacement | .acceptance _ => some true
  | _ => some false

def activation? (r : Result) : Option Mark :=
  match r.phase with
  | .replacement => do
    let a ← r.evidence.pacts.head?
    let x ← (r.evidence.delivery a r.terms.creditor).head?
    return x.src
  | .acceptance _ => r.evidence.pacts.head?.map Pact.src
  | _ => none

def incoming (r : Result) : Option Bool := r.active

def original (r : Result) : Option Bool :=
  match r.phase with
  | .invalid _ | .incomplete | .laterConsent | .consentOpen => none
  | .premature | .replacement => some false
  | .acceptance c =>
    match resolve r.premises c with
    | .released => some false
    | .releaseOpen | .priorityOpen | .printedVsRelease => none
    | _ => some true
  | _ => some true


def exited (r : Result) : Option Bool :=
  if r.phase == .premature then some false else r.original.map (!·)



def oldCoverRefusal? (r : Result) : Option Bool :=
  match r.comparison? with
  | none => none
  | some c =>
    if c.offered && r.exited == some (!c.refused) then some c.refused else none

def debtor (r : Result) (who : Person) : Option Bool :=
  if who == r.terms.original then r.original
  else if who == r.terms.incoming then r.incoming
  else none

end Result
end Life.Transfer
