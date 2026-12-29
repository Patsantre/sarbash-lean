import FixFilingMoney



set_option autoImplicit false
namespace Revision.FilingReview
open Life Life.Ledger Mixed

inductive Mode where
  | journal
  | checkBalance
  deriving Repr, DecidableEq



inductive Basis where
  | missing
  | ineligible (event : Event) (why : Gap)
  | eligible (event : Event) (claim : Claim)
  deriving Repr, DecidableEq

def basis (a : Model.Answer) (j : EventId) : Basis :=
  match a.book.lookup j with
  | none => .missing
  | some l => match candidate a j .repeatRegress with
    | .error g => .ineligible l.event g
    | .ok c => .eligible l.event c

inductive Problem where
  | noSource
  | ineligible (why : Gap)
  | wrongSource
  | wrongHolder
  | wrongDebtor
  | badOrder
  | zero
  | aboveLimit (limit : Money)
  | simultaneousEvent (id : EventId)
  | simultaneousFiling
  | duplicateDocument (key : Nat)
  | aboveBalance (remaining : Money)
  deriving Repr, DecidableEq

def form (f : Filing) (b : Basis) : Option Problem :=
  match b with
  | .missing => some .noSource
  | .ineligible _ g => some (.ineligible g)
  | .eligible e c =>
    if f.source != c.source then some .wrongSource
    else if f.byWhom != c.holder then some .wrongHolder
    else if f.against != c.debtor then some .wrongDebtor
    else if !earlier f.day f.order e then some .badOrder
    else if f.amount = 0 then some .zero
    else if f.amount > c.limit then some (.aboveLimit c.limit)
    else none

def sameTime (f : Filing) (d : Day) (o : Nat) : Bool := f.day == d && f.order == o



def conflict (es : List Event) (fs : List Filing) (f : Filing) : Option Problem :=
  match es.find? (fun e => sameTime f e.day e.order) with
  | some e => some (.simultaneousEvent e.id)
  | none =>
    if (fs.filter (fun g => sameTime f g.day g.order)).length > 1
    then some .simultaneousFiling else none

structure Row where
  filing : Filing
  origin : Basis
  previous : List Receipt
  collision : Option Problem
  deriving Repr, DecidableEq

def Row.spent (r : Row) : Money := totalPaid r.previous

def Row.available (r : Row) : Option Money :=
  match r.origin with
  | .eligible _ c => some (c.limit - r.spent)
  | _ => none



def Row.problem (r : Row) (mode : Mode) : Option Problem :=
  match form r.filing r.origin with
  | some err => some err
  | none => match r.collision with
    | some err => some err
    | none => match mode, r.available with
      | .checkBalance, some left =>
        if r.filing.amount > left then some (.aboveBalance left) else none
      | _, _ => none

def Row.valid (r : Row) (mode : Mode) : Bool := (r.problem mode).isNone



def Row.problemFor (r : Row) (expected : EventId) (mode : Mode) : Option Problem :=
  if r.filing.source = expected then r.problem mode else some .wrongSource

structure Decision where
  entry : Row
  journal : Option Problem
  controlled : Option Problem
  deriving Repr, DecidableEq

def Row.decision (r : Row) : Decision :=
  ⟨r,r.problem .journal,r.problem .checkBalance⟩

def visibleFilings (d : Day) (fs : List Filing) :=
  fs.filter (fun f => decide (f.day ≤ d))

def row (z : Answer) (rs : List Receipt) (fs : List Filing) (f : Filing) : Row :=
  ⟨f,basis z.principal f.source,preceding f.day f.order (fromSource f.source rs),
    conflict z.events fs f⟩



structure Audit where
  answer : Answer
  money : List Receipt
  rows : List Row

def audit (i : Input) (z : Answer) (fs : List Filing) : Audit :=
  let docs := visibleFilings i.story.raw.asOf fs
  let rs := payments i
  ⟨z,rs,docs.map (row z rs docs)⟩


def onAccepted (i : Input) (z : Answer) (_ok : evaluate i = .ok z) (fs : List Filing) :=
  audit i z fs

def run (i : Input) (fs : List Filing) : Except Error Audit :=
  (evaluate i).map (fun z => audit i z fs)


def Audit.decisions (a : Audit) : List Decision := a.rows.map Row.decision

def Audit.errors (a : Audit) (mode : Mode) : List Row :=
  a.rows.filter (fun r => !(r.valid mode))



def Audit.check (a : Audit) (mode : Mode) : Except (List Row) Unit :=
  match mode with
  | .journal => .ok ()
  | .checkBalance =>
    match a.errors mode with
    | [] => .ok ()
    | r :: rs => .error (r :: rs)

structure Report where
  source : EventId
  creditor : Person
  regress : Explanation
  confirmedOffer : Option Path
  receipts : List Receipt
  documents : List Row
  deriving Repr, DecidableEq

def Audit.report (a : Audit) (j : EventId) : Report :=
  let z := a.answer
  ⟨j,z.principal.h.terms.creditor,z.explain j .repeatRegress,confirmed z.principal z.evidence j,
    fromSource j a.money,a.rows.filter (fun r => r.filing.source == j)⟩



def Report.received (v : Report) : Money :=
  totalPaid (v.receipts.filter fun r => r.mark.path == .repeatRegress)



def Report.filed (v : Report) : Option Bool :=
  if v.documents.isEmpty then none else some true

def Report.validFiling (v : Report) (mode : Mode) : Option Bool :=
  if v.documents.isEmpty then none else some (v.documents.any (fun r => r.valid mode))

def Report.fullFiling (v : Report) (mode : Mode) (n : Money) : Bool :=
  v.documents.any (fun r => r.valid mode && r.filing.amount == n)



inductive Reading where
  | filing1239
  | receipt1238
  | proportional
  | firstReceipt
  | fullReceipt
  deriving Repr, DecidableEq

inductive Effect where
  | unconfirmed (why : E.Finding)
  | noFilingEvidence
  | invalidDocuments
  | pending
  | partialFiling
  | partialReceipt (paid limit : Money)
  | accrued (holder against : Person) (amount : Money)
  deriving Repr, DecidableEq




def Report.effect (v : Report) (mode : Mode) (reading : Reading) : Effect :=
  match v.regress.finding with
  | .title c _ =>
    let right := Effect.accrued c.debtor v.creditor
    let n := c.limit
    let paid := v.received
    match reading with
    | .filing1239 =>
      if v.fullFiling mode n then right n
      else match v.validFiling mode with
        | none => .noFilingEvidence
        | some false => .invalidDocuments
        | some true => .partialFiling
    | .receipt1238 =>
      if paid = 0 then .pending
      else if paid = n then right n
      else .partialReceipt paid n
    | .proportional => if paid = 0 then .pending else right paid
    | .firstReceipt => if paid = 0 then .pending else right n
    | .fullReceipt => if paid > 0 && paid == n then right n else .pending
  | other => .unconfirmed other

end Revision.FilingReview
