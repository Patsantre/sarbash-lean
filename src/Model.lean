import Timeline
import BRefusal
import Surety
import Ledger



set_option autoImplicit false
namespace Life.Model



inductive Funds where
  | unverified | ownExpense
  deriving Repr, DecidableEq

inductive OffsetBy where
  | unverified | creditor | counterparty
  deriving Repr, DecidableEq

structure Link where
  call : EventId
  policy : EventId
  forWhom : Person
  primary : Option EventId
  deriving Repr, DecidableEq

structure Recourse where
  payment : EventId
  source : EventId
  path : Ledger.Path
  deriving Repr, DecidableEq

structure Rules where
  release : Transfer.ReleaseRule
  afterRefusal : Transfer.AfterRefusal
  wording : Transfer.Wording
  priority : Transfer.Priority
  contractualConsent : Bool
  reading : Surety.Reading


  breachD : Option Day := none
  breachN : Option Day := none
  funds : Funds := .unverified
  offsetBy : OffsetBy := .unverified
  link : Option Link := none
  reimbursements : List Recourse := []
  deriving Repr, DecidableEq

structure Input where
  raw : History
  through : Option Day
  rules : Rules
  deriving Repr, DecidableEq

def observed (i : Input) : Bool := i.through.any fun d => i.raw.asOf ≤ d


def params (p : Rules) (day : Day) : Transfer.Premises :=
  ⟨some day, p.release, p.afterRefusal, p.wording, p.priority, p.contractualConsent⟩

def debt (h : History) (p : Rules) :=
  Transfer.evaluate h (params p h.asOf)

def change (r : Transfer.Result) : Surety.Transfer :=
  match r.active with
  | some false => .inactive
  | none => .unknown
  | some true =>
    match r.evidence.pacts.head?, r.activation? with
    | some a, some x => .effective a.src.id x.id r.exited
    | _, _ => .unknown



def ordinaryD (r : Transfer.Result) : Bool :=
  match r.mode? with
  | some .solidary | none => true
  | _ => false

def breached (day : Day) (left : Money) (liable : Option Bool)
    (since : Option Day) : Option Bool :=
  if left == 0 || liable == some false then some false
  else if liable == some true then since.map (fun d => decide (d ≤ day))
  else none

def facts (h : History) (p : Rules) (b : Ledger.Book) (last : Bool) : Surety.Premises :=
  let r := debt h p
  { transfer := change r, remaining := some b.remaining, used := some (b.creditedBy .surety)
    breachOriginal := breached h.asOf b.remaining r.original (if ordinaryD r then p.breachD else none)
    breachIncoming := breached h.asOf b.remaining r.incoming p.breachN
    reading := p.reading, observed := .full, endOfDay := last }

def prior (h : History) (e : Event) : History :=
  ⟨h.terms,e.day,h.events.takeWhile (fun x => x.id != e.id)⟩

def side (s : Surety.Report) (who : Person) : Option Surety.Position :=
  if who == s.original.person then some s.original
  else if who == s.incoming.person then some s.incoming else none



def fits (h : History) (p : Rules) (l : Ledger.Line) (path : Ledger.Path) : Bool :=
  let r := debt (prior h l.event) p
  match path with
  | .equalPair | .agreedShare _ => r.mode? == some .solidary
  | .incomingRight .. => r.comparison?.isSome && r.original == some true
  | .suretyRight => match l.flow with | .cash .surety .. => true | _ => false
  | .refund => true
  | _ => false

def review (h : History) (p : Rules) (b : Ledger.Book) (id : EventId)
    (path : Ledger.Path) : Except Ledger.Gap Ledger.Claim :=
  match b.lookup id with
  | none => .error .noSource
  | some l => if fits h p l path then Ledger.review b id (some path)
              else .error .outsideScope

def internal (h : History) (p : Rules) (b : Ledger.Book) (e : Event)
    (payer : Person) : Ledger.Decision :=
  match p.reimbursements.filter (fun a => a.payment == e.id) with
  | [a] =>
    match review h p b a.source a.path with
    | .error g => .unknown s!"внутренний расчёт #{a.source}, {repr g}"
    | .ok _ => .reimburse a.source a.path payer s!"отдельная гипотеза #{a.source}, {repr a.path}"
  | [] => .unknown "не указано основание внутреннего платежа"
  | _ => .unknown "конкурирующие основания одной выплаты"



def guarantor (h : History) (p : Rules) (b : Ledger.Book)
    (who : Person) (amount : Money) : Ledger.Decision :=
  match Surety.evaluate h (facts h p b false) with
  | .error issue => .unknown s!"поручительство на срезе, {repr issue}"
  | .ok s =>
    match s.contract, side s who with
    | some c, some x =>
      if x.cover.value == some true && x.covered.any (fun m => min amount b.remaining ≤ m)
      then .cash h.terms.surety
        s!"M1618/M1632, добровольно по #{c.issued.id} за {who}, {repr x.cover}, предел {repr x.covered}"
      else .unknown s!"за {who}, покрытие {repr x.cover}, предел {repr x.covered}, нужна квалификация"
    | _, _ => .unknown "для платежа П не установлены договор или лицо"

def qualify (p : Rules) : Ledger.Qualifier := fun h b e =>
  let t := h.terms
  let r := debt h p
  let src := (r.activation?.map Transfer.Mark.id, r.evidence.declines.map (fun x => x.src.id))
  match e.fact with
  | .paid payer payee who amount =>
    if payee != t.creditor then internal h p b e payer
    else if p.reimbursements.any (fun a => a.payment == e.id) then
      .unknown "несовместимы назначение и адресат возмещения"
    else if p.funds != .ownExpense then .unknown "не проверены назначение и носитель расхода"
    else if r.debtor who != some true then .unknown s!"обязанность лица {who} не установлена"
    else if payer == t.surety then guarantor h p b who amount
    else if r.debtor payer != some true then .unknown s!"плательщик {payer} не подтверждён как должник"
    else if payer == who then
      .cash payer s!"свой долг, открытие {repr (r.evidence.openings.map Transfer.Mark.id)}, режим {repr r.mode?}, {repr src}"
    else if payer == t.incoming && who == t.original && r.comparison?.isSome then
      .cash payer s!"Н за Д, M2764/M2768B, внутренний путь открыт, {repr src}"
    else .unknown "иное исполнение за третье лицо"
  | .offsetApplied who _ =>
    if r.debtor who != some true then .unknown "нет подтверждённой встречной пары с должником"
    else match p.offsetBy with
      | .unverified => .unknown "не подтверждены условия и получение заявления о зачёте"
      | .creditor => .offset t.creditor s!"M1179, действительный зачёт К против {who}, {repr src}"
      | .counterparty => .offset who s!"M1179, действительный зачёт {who} против К, {repr src}"
  | _ => .unknown "не денежная строка"

def ledger (h : History) (p : Rules) : Ledger.Assumptions :=
  ⟨some h.asOf,qualify p⟩

inductive Error where
  | chronology (reason : Timeline.Error)
  | incomplete (through : Option Day) (needed : Day)
  | transfer (reason : Transfer.Fault)
  | money (reason : Ledger.Issue)
  | cover (reason : Surety.Issue)
  | demand (id : EventId) (who : Person) (reason : String)
  | badAnnotation (id : EventId) (field why : String)
  | wrongCall (id : EventId) (why : String)
  | priorMoney (id : EventId) (reason : Ledger.Issue)
  | priorCover (id : EventId) (reason : Surety.Issue)
  deriving Repr




def markFault (t : Terms) (p : Rules) (e : Event) : Option Error :=
  let call := match e.fact with | .demand who _ => who == t.surety | _ => false
  let payment := match e.fact with | .paid _ dest _ _ => dest != t.creditor | _ => false
  if p.link.any (fun l => l.call == e.id) && !call then
    some (.badAnnotation e.id "link.call" "ожидалось требование к П")
  else if p.reimbursements.any (fun a => a.payment == e.id) && !payment then
    some (.badAnnotation e.id "reimbursements.payment" "ожидалась внутренняя выплата")
  else none

def markFaults (t : Terms) (p : Rules) : List Event → Option Error
  | [] => none
  | e :: es => match markFault t p e with
    | some err => some err
    | none => markFaults t p es


def onFile (h : History) (d : Surety.Request) : Bool :=
  decide (d.sent ∈ visible h) && decide (d.sent.fact = .demand d.person d.amount)



def checkPrimary (h : History) (p : Rules) (s : Surety.Report) : Option Error :=
  match s.facts.demand with
  | none => none
  | some d =>
    let r := debt (prior h d.sent) p
    if r.debtor d.person != some true then
      some (.demand d.sent.id d.person "роль на дату предъявления не установлена")
    else if (if d.person == h.terms.original then p.breachD else p.breachN).any
        (fun day => decide (d.sent.day < day)) then
      some (.demand d.sent.id d.person "требование до установленного дня нарушения вне опыта")
    else if (debt h p).activation?.any (fun x => (Transfer.mark d.sent).precedes x) then
      some (.demand d.sent.id d.person "требуется новая проверка после перевода")
    else none



structure Portion where
  demand : EventId
  prior : Money
  asked : Money
  credited : Money
  low : Money
  high : Money
  deriving Repr, DecidableEq

def portion (b : Ledger.Book) (s : Surety.Report) (who : Person) : Option Portion := do
  let d ← s.facts.demand
  if d.person != who then none else
  let l ← b.lookup d.sent.id
  if l.event != d.sent || d.amount > l.prior || b.remaining > l.prior then none else
  let x := l.prior - b.remaining
  return ⟨d.sent.id,l.prior,d.amount,x,d.amount-x,min d.amount b.remaining⟩




def restrictAmount (top : Option Money) (base : Money) : Option Money :=
  if base == 0 then some 0 else top.map (min base)

structure Estimate where
  policy : Option EventId
  covered : Option Money
  exhausted : Bool
  selected : Surety.Gate
  blocked : Bool
  limitedByDemand : Bool
  portion : Option Portion
  low : Option Money
  high : Option Money
  deriving Repr, DecidableEq

def Estimate.certain (v : Estimate) : Option Money :=
  if v.low == v.high then v.low else none

def fitsAmount (n : Money) (cap : Option Money) : Option Bool :=
  cap.map (fun m => decide (n ≤ m))

def Estimate.within (v : Estimate) (n : Money) : Option Bool :=
  let lo := fitsAmount n v.low
  if lo == fitsAmount n v.high then lo else none


def estimate (p : Rules) (b : Ledger.Book) (s : Surety.Report)
    (x : Surety.Position) : Estimate :=
  let full := s.contract.any (fun c => c.limit == b.creditedBy .surety)
  let sub := s.contract.any Surety.Contract.subsidiary
  let gate := Surety.gate p.reading.filters x.response.ground x.remedies.bar
  let stop := sub && gate.value == some false
  let part := portion b s x.person
  let limits : Option Money × Option Money :=
    if full || stop || x.maximum == some 0 then (some 0,some 0)
    else if !sub then (x.maximum,x.maximum)
    else match part with
      | none => (none,none)
      | some u => (restrictAmount x.maximum u.low,restrictAmount x.maximum u.high)
  ⟨s.contract.map (fun c => c.issued.id),if full then some 0 else x.covered,
   full,gate,stop,sub,part,limits.1,limits.2⟩

structure Hearing where
  request : Surety.Request
  preceding : History
  rest : Money
  spent : Money
  mode : Option Transfer.Mode
  target : Option Link
  position : Option Surety.Position
  assessment : Option Estimate

  within : Option Bool
  deriving Repr

def bindCall (h : History) (p : Rules) (b : Ledger.Book)
    (s : Surety.Report) (q : Surety.Request) : Except Error Hearing :=
  let a : Hearing := ⟨q,h,b.remaining,b.creditedBy .surety,(debt h p).mode?,p.link,none,none,none⟩
  match p.link with
  | none => .ok a
  | some l =>
    if l.call != q.sent.id || (s.contract.map (fun c => c.issued.id)) != some l.policy then
      .error (.wrongCall q.sent.id "не совпадает обращение или нет предшествующего договора")
    else if l.primary.any (fun i => !(s.facts.demand.any fun d =>
        d.sent.id == i && d.person == l.forWhom && onFile h d)) then
      .error (.wrongCall q.sent.id "нет такого требования к этому лицу в префиксе")
    else if l.primary.isNone && s.contract.any Surety.Contract.subsidiary then
      .error (.wrongCall q.sent.id "для субсидиарного обращения не названо требование")
    else match side s l.forWhom with
      | none => .error (.wrongCall q.sent.id "неверное лицо")
      | some x =>
        let v := estimate p b s x
        .ok {a with position := some x, assessment := some v, within := v.within q.amount}

def hearing (h : History) (p : Rules) (q : Surety.Request) : Except Error Hearing :=
  let u := prior h q.sent
  match Ledger.evaluate u (ledger u p) with
  | .error err => .error (.priorMoney q.sent.id err)
  | .ok b =>
    match Surety.evaluate u (facts u p b false) with
    | .error err => .error (.priorCover q.sent.id err)
    | .ok s => bindCall u p b s q

def inspect (h : History) (p : Rules) (s : Surety.Report) : Except Error (Option Hearing) :=
  match checkPrimary h p s with
  | some err => .error err
  | none =>
    match s.facts.callSent with
    | none => .ok none
    | some q =>
      if onFile h q && q.person == h.terms.surety then (hearing h p q).map some
      else .error (.wrongCall q.sent.id "нет факта обращения к П")

structure Answer where
  h : History
  rules : Rules
  book : Ledger.Book
  security : Surety.Report
  call : Option Hearing
  deriving Repr

def Answer.transfer (a : Answer) := debt a.h a.rules
def Answer.spent (a : Answer) := a.book.creditedBy .surety
def Answer.oldEstimate (a : Answer) := estimate a.rules a.book a.security a.security.original
def Answer.newEstimate (a : Answer) := estimate a.rules a.book a.security a.security.incoming
def Answer.review (a : Answer) := Model.review a.h a.rules a.book



structure Liability where
  person : Person
  creditor : Person
  participates : Option Bool
  ceiling : Option Money
  asPrimary : Option Money
  deriving Repr, DecidableEq

def liability (who creditor : Person) (member : Option Bool)
    (primary : Bool) (rest : Money) : Liability :=
  let ceiling := if rest == 0 then some 0 else member.map (fun yes => if yes then rest else 0)
  ⟨who, creditor, member, ceiling, if primary || ceiling == some 0 then ceiling else none⟩

def Answer.original (a : Answer) : Liability :=
  liability a.h.terms.original a.h.terms.creditor a.transfer.original
    (ordinaryD a.transfer) a.book.remaining
def Answer.incoming (a : Answer) : Liability :=
  liability a.h.terms.incoming a.h.terms.creditor a.transfer.incoming true a.book.remaining



def Answer.secondaryD (a : Answer) : Option Money :=
  if a.transfer.mode? != some .subsidiary then none
  else if a.book.remaining == 0 then some 0
  else
    let n := a.security.incoming
    match n.together.value, n.breach with
    | some false, _ | _, some false => some 0
    | some true, some true => do
      let part ← portion a.book a.security n.person
      if part.low == part.high then some part.low else none
    | _, _ => none

def transferFault (r : Transfer.Result) : Option Transfer.Fault :=
  match r.phase with | .invalid f => some f | _ => none

def onSlice (h : History) (p : Rules) : Except Error Answer :=
  match markFaults h.terms p h.events with
  | some err => .error err
  | none =>
   match transferFault (debt h p) with
   | some f => .error (.transfer f)
   | none =>
    match Ledger.evaluate h (ledger h p) with
    | .error e => .error (.money e)
    | .ok b =>
      match Surety.evaluate h (facts h p b true) with
      | .error e => .error (.cover e)
      | .ok s =>
        match inspect h p s with
        | .error e => .error e
        | .ok c => .ok ⟨h,p,b,s,c⟩

def evaluate (i : Input) : Except Error Answer :=
  match Timeline.prepare i.raw with
  | .error e => .error (.chronology e)
  | .ok h => if observed i then onSlice h i.rules
             else .error (.incomplete i.through i.raw.asOf)

end Life.Model
