import Story




set_option autoImplicit false
namespace Life.Surety

inductive Transfer where
  | inactive
  | effective (agreement startEvent : EventId) (originalLeft : Option Bool)
  | unknown
  deriving Repr, DecidableEq

inductive Observation where
  | incomplete
  | through (last : Day)
  | full
  deriving Repr, DecidableEq

inductive OldReading where
  | byPerson | whole
  deriving Repr, DecidableEq

inductive Clock where
  | dispatch | receipt
  deriving Repr, DecidableEq

inductive Filters where
  | together | isolated
  deriving Repr, DecidableEq

structure Reading where
  old : OldReading
  notice : Clock
  reply : Clock
  refusal : Clock
  filters : Filters
  deriving Repr, DecidableEq

def contextual : Reading := ⟨.byPerson, .dispatch, .receipt, .receipt, .together⟩

structure Premises where
  transfer : Transfer
  remaining : Option Money

  used : Option Money
  breachOriginal : Option Bool := none
  breachIncoming : Option Bool := none
  reading : Reading
  observed : Observation
  endOfDay : Bool := true
  deriving Repr, DecidableEq

def elapsed (today : Day) (endOfDay : Bool) (last : Day) : Bool :=
  decide (last < today) || (today == last && endOfDay)

def complete (today : Day) (p : Premises) : Bool :=
  match p.observed with
  | .full => true
  | .through d => p.endOfDay && d == today
  | .incomplete => false

def observedDay (o : Observation) (last : Day) : Bool :=
  match o with
  | .full => true
  | .through d => decide (last ≤ d)
  | .incomplete => false


def recorded (closed present : Bool) : Option Bool :=
  if present then some true else if closed then some false else none

def either : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

inductive Issue where
  | missingOpening
  | invalidParties
  | duplicate (id : EventId)
  | badOrder (first next : EventId)
  | unsupported (id : EventId) (what : String)
  | badLink (id target : EventId)
  | badDeadline (id : EventId)
  | badTransfer (agreement startEvent : EventId)
  | observationBeyondCut
  | badBalance
  | badUse
  deriving Repr, DecidableEq

structure Contract where
  issued : Event
  limit : Money
  subsidiary : Bool
  deriving Repr, DecidableEq

structure Request where
  sent : Event
  person : Person
  amount : Money
  deriving Repr, DecidableEq

structure Deadline where
  evidence : Event
  last : Day
  deriving Repr, DecidableEq

structure Means where
  evidence : Event
  offset : Money
  debit : Money
  specialBar : Bool
  deriving Repr, DecidableEq


structure Frame where
  opening : Option Event := none
  agreement : Option Event := none
  releaseDeclined : Option Event := none
  policy : Option Event := none
  noticeSent : Option Event := none
  noticeReceived : Option Event := none
  consentOld : Option Event := none
  consentNew : Option Event := none
  consentBy : Option Deadline := none
  demand : Option Request := none
  delivered : Option Event := none
  answerBy : Option Deadline := none
  answerSent : Option Event := none
  answerReceived : Option Event := none
  ways : List Means := []
  callSent : Option Request := none
  callReceived : Option Event := none
  offsets : List Event := []
  payments : List Event := []
  deriving Repr

def sameId (x : Option Event) (id : EventId) := x.any (fun e => e.id == id)
def need (e : Event) (x : Option Event) (id : EventId) : Except Issue Unit :=
  if sameId x id then .ok () else .error (.badLink e.id id)

def single {α : Type} (e : Event) (x : Option α) (what : String) : Except Issue Unit :=
  if x.isSome then .error (.unsupported e.id what) else .ok ()

def primary (v : Frame) := v.demand.map Request.sent



def step (t : Terms) (past : List Event) (v : Frame) (e : Event) : Except Issue Frame := do
  if past.any (fun x => x.id == e.id) then throw (.duplicate e.id)
  if let some prev := past.head? then
    if !(before prev e) then throw (.badOrder prev.id e.id)
  if v.opening.isNone && e.fact != .opened then throw .missingOpening
  match e.fact with
  | .opened =>
    single e v.opening "повторное открытие"
    return { v with opening := some e }
  | .agreed .. =>
    single e v.agreement "несколько соглашений о переводе"
    return { v with agreement := some e }
  | .releaseDeclined a _ =>
    need e v.agreement a
    single e v.releaseDeclined "повтор отказа от освобождения"
    return { v with releaseDeclined := some e }
  | .noticeSent a who =>
    need e v.agreement a
    if who != t.surety then return v
    single e v.noticeSent "повтор извещения поручителя"
    return { v with noticeSent := some e }
  | .noticeReceived n =>
    if !sameId v.noticeSent n then
      if past.any (fun x => x.id == n && match x.fact with
        | .noticeSent _ who => who != t.surety
        | _ => false) then return v
      throw (.badLink e.id n)
    single e v.noticeReceived "повтор получения извещения поручителем"
    return { v with noticeReceived := some e }
  | .security who _ _ =>
    single e v.policy "несколько договоров поручительства"
    if who != t.original then throw (.unsupported e.id "исходное поручительство за другое лицо")
    return { v with policy := some e }
  | .coverageConsent s a who =>
    need e v.policy s
    need e v.agreement a
    if who == t.original then
      single e v.consentOld "повтор согласия за прежнего"
      return { v with consentOld := some e }
    if who != t.incoming then throw (.unsupported e.id "неизвестное лицо в согласии")
    single e v.consentNew "повтор согласия за нового"
    return { v with consentNew := some e }
  | .coverageDeadline s n last =>
    need e v.policy s
    if !sameId v.noticeSent n && !sameId v.noticeReceived n then throw (.badLink e.id n)
    single e v.consentBy "несколько сроков согласия"
    if v.noticeSent.any (fun x => decide (last < x.day)) then throw (.badDeadline e.id)
    return { v with consentBy := some ⟨e,last⟩ }
  | .demand who amount =>
    if amount == 0 then throw (.unsupported e.id "нулевое требование")
    if who == t.surety then
      single e v.callSent "повтор обращения к поручителю"
      return { v with callSent := some ⟨e,who,amount⟩ }
    if who != t.original && who != t.incoming then
      throw (.unsupported e.id "требование вне пары должников")
    single e v.demand "несколько требований к основным должникам"
    return { v with demand := some ⟨e,who,amount⟩ }
  | .demandReceived d =>
    if sameId (v.callSent.map Request.sent) d then
      single e v.callReceived "повтор получения требования поручителем"
      return { v with callReceived := some e }
    need e (primary v) d
    single e v.delivered "повтор получения требования"
    return { v with delivered := some e }
  | .replyDeadline d last =>
    need e (primary v) d
    single e v.answerBy "несколько сроков ответа"
    if (primary v).any (fun x => decide (last < x.day)) then throw (.badDeadline e.id)
    return { v with answerBy := some ⟨e,last⟩ }
  | .replySent d _ =>
    need e (primary v) d
    single e v.answerSent "несколько ответов"
    return { v with answerSent := some e }
  | .replyReceived s =>
    need e v.answerSent s
    single e v.answerReceived "повтор получения ответа"
    return { v with answerReceived := some e }
  | .remedies d o b bar =>
    need e (primary v) d
    return { v with ways := ⟨e,o,b,bar⟩ :: v.ways }
  | .offsetApplied .. => return { v with offsets := e :: v.offsets }
  | .paid .. => return { v with payments := e :: v.payments }
  | .creditorConsent => return v

def scan (t : Terms) (past : List Event) (v : Frame) : List Event → Except Issue Frame
  | [] => .ok v
  | e :: rest => do
    let w ← step t past v e
    scan t (e :: past) w rest

def pick {α : Type} (f : Event → Option α) : List Event → Option α
  | [] => none
  | x :: xs => match f x with
    | some a => some a
    | none => pick f xs

def readPolicy (original : Person) (e : Event) : Option Contract :=
  match e.fact with
  | .security who lim sub =>
    if who == original then some ⟨e,lim,sub⟩ else none
  | _ => none

def policy (h : History) := pick (readPolicy h.terms.original) (visible h)

def matchingConsent (s a : EventId) (person : Person) (e : Event) : Option Event :=
  if e.fact = .coverageConsent s a person then some e else none

def consent (h : History) (s a : EventId) :=
  pick (matchingConsent s a h.terms.incoming) (visible h)

def start? (h : History) (p : Premises) : Option Event :=
  match p.transfer with
  | .effective _ k _ => (visible h).find? (fun x => x.id == k)
  | _ => none


def timeAnchor (h : History) (a : Event) (x : Event) : Bool :=
  if x.id == a.id then true
  else before a x && match x.fact with
    | .creditorConsent => true
    | .noticeSent id who => id == a.id && who == h.terms.creditor
    | .noticeReceived n => (visible h).any fun e =>
        e.id == n && e.fact == .noticeSent a.id h.terms.creditor && before e x
    | _ => false

def facePaid (t : Terms) (xs : List Event) : Money :=
  xs.foldl (fun total e => match e.fact with
    | .paid payer payee _ n =>
      if payer == t.surety && payee == t.creditor then total + n else total
    | _ => total) 0

def validate (h : History) (p : Premises) : Except Issue Frame := do
  let t := h.terms
  if [t.creditor,t.original,t.incoming,t.surety].eraseDups.length != 4 then
    throw .invalidParties
  let v ← scan t [] {} (visible h)
  if v.opening.isNone then throw .missingOpening
  if let .through d := p.observed then
    if !elapsed h.asOf p.endOfDay d then throw .observationBeyondCut
  if let some r := p.remaining then
    if r > t.principal then throw .badBalance
  if let some u := p.used then
    if u > ((policy h).map Contract.limit).getD 0 || u > facePaid t v.payments ||
        u + p.remaining.getD 0 > t.principal then throw .badUse
  if let .effective a k _ := p.transfer then
    match v.agreement, start? h p with
    | some ag, some x =>
      if ag.id != a || !timeAnchor h ag x then throw (.badTransfer a k)
      if let some s := v.policy then
        if !before s x then throw (.unsupported s.id "новое поручительство после перевода")
      if let some n := v.noticeSent then
        if !before x n || v.policy.any (fun s => !before s n) then
          throw (.unsupported n.id "извещение поручителя до действия перевода или выдачи поручительства")
      if let some d := v.demand then
        if d.person == t.incoming && !before x d.sent then
          throw (.unsupported d.sent.id "требование к новому до действия перевода")
    | _, _ => throw (.badTransfer a k)
  if let some d := v.consentBy then
    if p.reading.notice == .receipt && v.noticeReceived.any (fun e => decide (d.last < e.day)) then
      throw (.badDeadline d.evidence.id)
  if let some d := v.answerBy then
    if v.delivered.any (fun e => decide (d.last < e.day)) then throw (.badDeadline d.evidence.id)
  if let some e := v.answerSent then
    if v.delivered.any (fun x => !(before x e)) then throw (.badOrder (v.delivered.getD e).id e.id)
  return v


def point (clock : Clock) (sent received : Option Event) :=
  match clock with
  | .dispatch => sent
  | .receipt => received

def noticePoint (p : Premises) (v : Frame) :=
  point p.reading.notice v.noticeSent v.noticeReceived

def consentElapsed (today : Day) (p : Premises) (v : Frame) : Option Bool :=
  if (noticePoint p v).isNone then recorded (complete today p) false
  else v.consentBy.map (fun d => elapsed today p.endOfDay d.last)

inductive Approval where
  | prior | timely | absent | late | running | missingNotice | missingDeadline
  | incomplete | unclearSequence | outside
  deriving Repr, DecidableEq

def Approval.valid : Approval → Option Bool
  | .prior | .timely => some true
  | .absent | .late => some false
  | _ => none

def afterNotice (today : Day) (p : Premises) (v : Frame) (answer : Option Event) : Approval :=
  if (noticePoint p v).isNone then .missingNotice
  else match v.consentBy with
    | none => .missingDeadline
    | some d =>
      if answer.any (fun e => decide (e.day ≤ d.last)) then
        if v.noticeReceived.any (fun r => answer.any (before r)) then .timely
        else .unclearSequence
      else if !elapsed today p.endOfDay d.last then .running
      else if !observedDay p.observed d.last then .incomplete
      else if answer.isSome then .late else .absent

def approval (h : History) (p : Premises) (v : Frame) : Approval :=
  match policy h, p.transfer with
  | some s, .effective a _ _ =>
    let answer := consent h s.issued.id a
    if answer.any (fun e => (start? h p).any (before e)) then .prior
    else afterNotice h.asOf p v answer
  | _, _ => .outside


def stop (sent ended approved : Option Bool) : Option Bool :=
  match sent, ended, approved with
  | some false, _, _ | _, some false, _ | _, _, some true => some false
  | some true, some true, some false => some true
  | _, _, _ => none

inductive Cover where
  | retained | byConsent
  | noPolicy | originalLeft | broadStop | noTransfer | noTimelyConsent
  | policyUnknown | transferUnknown | stopUnknown | consentOpen
  deriving Repr, DecidableEq

def Cover.value : Cover → Option Bool
  | .retained | .byConsent => some true
  | .noPolicy | .originalLeft | .broadStop | .noTransfer | .noTimelyConsent => some false
  | _ => none

def oldRule (reading : OldReading) (left cut : Option Bool) : Cover :=
  match left with
  | none => .transferUnknown
  | some true => .originalLeft
  | some false =>
    match reading, cut with
    | .byPerson, _ | .whole, some false => .retained
    | .whole, some true => .broadStop
    | .whole, none => .stopUnknown

def missingPolicy (h : History) (p : Premises) : Cover :=
  if complete h.asOf p then .noPolicy else .policyUnknown

def cutoff (h : History) (p : Premises) (v : Frame) : Option Bool :=
  stop (recorded (complete h.asOf p) v.noticeSent.isSome)
    (consentElapsed h.asOf p v) (approval h p v).valid

def originalCover (h : History) (p : Premises) (v : Frame) : Cover :=
  if (policy h).isNone then missingPolicy h p
  else match p.transfer with
    | .inactive => .retained
    | .unknown => .transferUnknown
    | .effective _ _ left => oldRule p.reading.old left (cutoff h p v)

def incomingCover (h : History) (p : Premises) (v : Frame) : Cover :=
  if (policy h).isNone then missingPolicy h p
  else match p.transfer with
    | .inactive => .noTransfer
    | .unknown => .transferUnknown
    | .effective .. =>
      match (approval h p v).valid with
      | some true => .byConsent
      | some false => .noTimelyConsent
      | none => .consentOpen


def offered (v : Frame) : Bool :=
  v.agreement.any fun e => match e.fact with
    | .agreed .creditorAndIncoming _ true => true
    | _ => false

def declined (v : Frame) : Bool :=
  v.releaseDeclined.any fun e => match e.fact with
    | .releaseDeclined _ effective => effective
    | _ => false

def comparable1865 (h : History) (p : Premises) (v : Frame) : Bool :=
  match p.transfer with
  | .effective _ _ (some left) =>
    h.terms.business && offered v && (policy h).isSome &&
    (if left then complete h.asOf p && !declined v else declined v) &&
    v.noticeSent.isSome && (consentElapsed h.asOf p v).isSome &&
    (approval h p v).valid.isSome
  | _ => false



def missed (today : Day) (endOfDay : Bool) (o : Observation) (last : Day)
    (whenKnown : Option Day) : Option Bool :=
  if whenKnown.any (fun d => decide (d ≤ last)) then some false
  else if !elapsed today endOfDay last then some false
  else if observedDay o last then some true else none

def silence (today : Day) (p : Premises) (v : Frame) (clock : Clock) : Option Bool :=
  v.answerBy.bind fun d =>
    missed today p.endOfDay p.observed d.last ((point clock v.answerSent v.answerReceived).map Event.day)

def denial (v : Frame) : Option Bool :=
  v.answerSent.bind fun e => match e.fact with
    | .replySent _ b => some b
    | _ => none

def refused (today : Day) (p : Premises) (v : Frame) : Option Bool :=
  if (point p.reading.refusal v.answerSent v.answerReceived).isSome then denial v
  else recorded (complete today p) false

structure Response where
  presented : Option Bool
  received : Option Bool
  denialSent : Option Bool
  refusal : Option Bool
  expired : Option Bool
  noReceiptInTime : Option Bool
  noDispatchInTime : Option Bool
  ground : Option Bool
  deriving Repr, DecidableEq



def response (today : Day) (p : Premises) (v : Frame) (who : Person) : Response :=
  let closed := complete today p
  let relevant := v.demand.any (fun d => d.person == who)
  let presented := recorded closed relevant
  if !relevant then
    ⟨presented, none, none, none, none, none, none, presented⟩
  else
    let received := recorded closed v.delivered.isSome
    let refusal := refused today p v
    let ground := if received == some true then
        either refusal (silence today p v p.reading.reply)
      else received
    ⟨presented, received, denial v, refusal,
     v.answerBy.map (fun d => elapsed today p.endOfDay d.last),
     silence today p v .receipt, silence today p v .dispatch, ground⟩


inductive Extent where
  | zero | part | full | unknown
  deriving Repr, DecidableEq

def extent (base available : Money) : Extent :=
  if base == 0 then .unknown
  else if available == 0 then .zero
  else if base ≤ available then .full else .part

inductive Obstacle where
  | clear | barred | partialMeans | unknown
  deriving Repr, DecidableEq

def obstacle (o b : Extent) (special : Option Bool) : Obstacle :=
  if special == some true || o == .full || b == .full then .barred
  else if o == .part || b == .part then .partialMeans
  else if special == some false && o == .zero && b == .zero then .clear
  else .unknown


inductive Withholding where
  | possible | partialOpen | noOffset | unknown
  deriving Repr, DecidableEq

def withholding : Extent → Withholding
  | .full => .possible
  | .part => .partialOpen
  | .zero => .noOffset
  | .unknown => .unknown

structure Remedies where
  base : Option Money := none
  current : Option Means := none
  stale : Bool := false
  offset : Extent := .unknown
  debit : Extent := .unknown
  special : Option Bool := none
  bar : Obstacle := .unknown
  defense : Withholding := .unknown
  deriving Repr, DecidableEq

def external (t : Terms) (e : Event) : Bool :=
  match e.fact with
  | .paid _ toWhom _ _ => toWhom == t.creditor
  | .offsetApplied .. => true
  | _ => false

def remedies (h : History) (p : Premises) (v : Frame) (who : Person) : Remedies := Id.run do
  let some d := v.demand | return {}
  if d.person != who then return {}
  let base := p.remaining.map (min d.amount)
  let some m := v.ways.head? | return { base }

  let stale := (visible h).any (fun e => before m.evidence e && external h.terms e)
    || (start? h p).any (before m.evidence)
  if stale || !complete h.asOf p then return { base, stale }
  let o := extent (base.getD 0) m.offset
  let b := extent (base.getD 0) m.debit
  let special := some m.specialBar
  return ⟨base, some m, false, o, b, special, obstacle o b special, withholding o⟩

inductive Gate where
  | pass | preliminaryFailed | prohibited | partialMeans | insufficient
  deriving Repr, DecidableEq

def Gate.value : Gate → Option Bool
  | .pass => some true
  | .preliminaryFailed | .prohibited => some false
  | _ => none


def gate (f : Filters) (ground : Option Bool) (bar : Obstacle) : Gate :=
  if ground == some false then .preliminaryFailed
  else if f == .together && bar == .barred then .prohibited
  else if ground != some true then .insufficient
  else if f == .isolated || bar == .clear then .pass
  else if bar == .partialMeans then .partialMeans
  else .insufficient


def capacity (limit used remaining : Money) := min (limit - used) remaining

def covered (s : Option Contract) (p : Premises) (c : Cover) : Option Money :=
  if c.value == some false || p.remaining == some 0 then some 0
  else if c.value != some true then none
  else do
    let a ← s
    let u ← p.used
    let r ← p.remaining
    return capacity a.limit u r

inductive Access where
  | direct | subsidiary | uncovered | noBalance | noBreach
  | preliminaryFailed | prohibited | partialMeans | uncertain
  deriving Repr, DecidableEq

def access (s : Option Contract) (c : Cover) (amount : Option Money)
    (breach : Option Bool) (g : Gate) : Access :=
  if c.value == some false then .uncovered
  else if amount == some 0 then .noBalance
  else if breach == some false then .noBreach
  else if c.value != some true || breach.isNone || amount.isNone then .uncertain
  else match s with
    | none => .uncertain
    | some a =>
      if !a.subsidiary then .direct
      else match g with
        | .pass => .subsidiary
        | .preliminaryFailed => .preliminaryFailed
        | .prohibited => .prohibited
        | .partialMeans => .partialMeans
        | .insufficient => .uncertain

def maximum (a : Access) (amount base : Option Money) : Option Money :=
  match a with
  | .direct => amount
  | .subsidiary => do return min (← amount) (← base)
  | .partialMeans | .uncertain => none
  | _ => some 0

structure Position where
  person : Person
  cover : Cover
  covered : Option Money
  breach : Option Bool
  response : Response
  remedies : Remedies
  together : Gate
  isolated : Gate
  access : Access
  maximum : Option Money
  deriving Repr, DecidableEq

def position (h : History) (p : Premises) (v : Frame)
    (who : Person) (c : Cover) (breach : Option Bool) : Position :=
  let amount := covered (policy h) p c
  let r := response h.asOf p v who
  let m := remedies h p v who
  let a := access (policy h) c amount breach (gate p.reading.filters r.ground m.bar)
  ⟨who, c, amount, breach, r, m, gate .together r.ground m.bar,
   gate .isolated r.ground m.bar, a, maximum a amount m.base⟩

structure Report where
  facts : Frame
  contract : Option Contract
  noticeDispatched : Option Bool
  noticeDelivered : Option Bool
  windowOver : Option Bool
  approval : Approval
  broadCut : Option Bool
  comparable1865 : Bool
  original : Position
  incoming : Position
  deriving Repr

def report (h : History) (p : Premises) (v : Frame) : Report :=
  ⟨v, policy h, recorded (complete h.asOf p) v.noticeSent.isSome,
   recorded (complete h.asOf p) v.noticeReceived.isSome,
   consentElapsed h.asOf p v, approval h p v, cutoff h p v, comparable1865 h p v,
   position h p v h.terms.original (originalCover h p v) p.breachOriginal,
   position h p v h.terms.incoming (incomingCover h p v) p.breachIncoming⟩

def evaluate (h : History) (p : Premises) : Except Issue Report :=
  match validate h p with
  | .error e => .error e
  | .ok v => .ok (report h p v)


theorem evaluated {h : History} {p : Premises} {r : Report} (ok : evaluate h p = .ok r) :
    ∃ v, validate h p = .ok v ∧ r = report h p v := by
  unfold evaluate at ok
  split at ok
  · contradiction
  · exact ⟨_, by assumption, (Except.ok.inj ok).symm⟩

theorem picked {α : Type} {f : Event → Option α} {xs : List Event} {a : α}
    (yes : pick f xs = some a) : ∃ x ∈ xs, f x = some a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases hx : f x with
    | none =>
      obtain ⟨e,he,hf⟩ := ih (by simpa [pick,hx] using yes)
      exact ⟨e,List.mem_cons.mpr (Or.inr he),hf⟩
    | some b =>
      exact ⟨x,List.mem_cons.mpr (Or.inl rfl),by simpa [pick,hx] using yes⟩

theorem policySource {h : History} {s : Contract} (hs : policy h = some s) :
    s.issued ∈ visible h ∧ s.issued.fact = .security h.terms.original s.limit s.subsidiary := by
  obtain ⟨e,he,hf⟩ := picked hs
  cases eq : e.fact <;> simp [readPolicy,eq] at hf
  rename_i who lim sub
  obtain ⟨hw,rfl⟩ := hf
  exact ⟨he,by simp [eq,hw]⟩

theorem noApprovalFromSilence (today : Day) (p : Premises) (v : Frame) :
    (afterNotice today p v none).valid ≠ some true := by
  unfold afterNotice
  split
  · decide
  · split
    · decide
    · simp only [Option.any, Bool.false_eq_true, ↓reduceIte, Option.isSome]
      split
      · decide
      · split <;> decide

theorem consentSource {h : History} {s a : EventId} {e : Event}
    (yes : consent h s a = some e) :
    e ∈ visible h ∧ e.fact = .coverageConsent s a h.terms.incoming := by
  obtain ⟨x,hx,hf⟩ := picked yes
  unfold matchingConsent at hf
  split at hf
  · cases hf
    exact ⟨hx,by assumption⟩
  · contradiction

theorem noSubstitution {h : History} {p : Premises} {r : Report}
    (ok : evaluate h p = .ok r) (yes : r.incoming.cover.value = some true) :
    r.incoming.person = h.terms.incoming ∧
    ∃ (s : Contract) (a k : EventId) (left : Option Bool) (e : Event),
      r.contract = some s ∧ p.transfer = .effective a k left ∧
      s.issued ∈ visible h ∧ s.issued.fact = .security h.terms.original s.limit s.subsidiary ∧
      e ∈ visible h ∧ e.fact = .coverageConsent s.issued.id a h.terms.incoming := by
  obtain ⟨v,_,rfl⟩ := evaluated ok
  refine ⟨rfl, ?_⟩
  change (incomingCover h p v).value = some true at yes
  unfold incomingCover at yes
  split at yes
  · unfold missingPolicy at yes
    split at yes <;> contradiction
  · rename_i present
    cases hp : policy h with
    | none => simp [hp] at present
    | some s =>
      cases ht : p.transfer with
      | inactive | unknown => simp [ht,Cover.value] at yes
      | effective a k left =>
        have ha : (approval h p v).valid = some true := by
          cases eq : (approval h p v).valid with
          | none => simp [ht,eq,Cover.value] at yes
          | some b => cases b <;> simp_all [Cover.value]
        obtain ⟨e,he⟩ : ∃ e, consent h s.issued.id a = some e := by
          cases ec : consent h s.issued.id a with
          | some e => exact ⟨e,rfl⟩
          | none =>
            have err := noApprovalFromSilence h.asOf p v
            exact False.elim (err (by simpa [approval,hp,ht,ec,Option.any] using ha))
        exact ⟨s,a,k,left,e,hp,rfl,(policySource hp).1,(policySource hp).2,consentSource he⟩

theorem capacityBounds (limit used rest : Money) :
    capacity limit used rest ≤ rest ∧ capacity limit used rest ≤ limit - used := by
  exact ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

theorem positiveCover {s : Option Contract} {p : Premises} {c : Cover} {n : Money}
    (value : covered s p c = some n) (positive : 0 < n) :
    c.value = some true ∧ ∃ a u m, s = some a ∧ p.used = some u ∧ p.remaining = some m ∧
      n = capacity a.limit u m := by
  unfold covered at value
  split at value
  · cases value; exact False.elim ((Nat.lt_irrefl 0) positive)
  split at value
  · contradiction
  rename_i yes
  have h : c.value = some true := by simpa using yes
  refine ⟨h,?_⟩
  cases s with
  | none => contradiction
  | some a =>
    cases hu : p.used with
    | none => simp [hu] at value
    | some u =>
      cases hm : p.remaining with
      | none => simp [hu,hm] at value
      | some m => exact ⟨a,u,m,rfl,rfl,rfl,by simpa [hu,hm] using value.symm⟩

theorem amountBound {h : History} {p : Premises} {r : Report} {x : Position} {n : Money}
    (ok : evaluate h p = .ok r) (side : x = r.original ∨ x = r.incoming)
    (value : x.covered = some n) (positive : 0 < n) :
    x.cover.value = some true ∧
    ∃ s u m, r.contract = some s ∧ p.used = some u ∧ p.remaining = some m ∧
      s.issued ∈ visible h ∧ s.issued.fact = .security h.terms.original s.limit s.subsidiary ∧
      n ≤ m ∧ n + u ≤ s.limit := by
  obtain ⟨v,_,rfl⟩ := evaluated ok
  have cv : covered (policy h) p x.cover = some n := by
    rcases side with rfl | rfl <;> exact value
  obtain ⟨yes,s,u,m,hs,hu,hm,hn⟩ := positiveCover cv positive
  have le := capacityBounds s.limit u m
  subst n
  refine ⟨yes,s,u,m,hs,hu,hm,(policySource hs).1,(policySource hs).2,le.1,?_⟩
  have lt := Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le positive le.2)
  exact Nat.le_trans (Nat.add_le_add_right le.2 u) (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_lt lt)))

theorem maximumBound {a : Access} {amount base : Option Money} {n : Money}
    (value : maximum a amount base = some n) (positive : 0 < n) :
    ∃ m, amount = some m ∧ n ≤ m := by
  cases a <;> simp [maximum] at value
  · exact ⟨n,value,Nat.le_refl _⟩
  · cases amount <;> cases base <;> simp_all
    subst n
    exact Nat.min_le_left _ _
  all_goals subst n; exact False.elim ((Nat.lt_irrefl 0) positive)

theorem noUnobservedTimeout {today last : Day} {day : Option Day}
    {finalDay : Bool} {o : Observation} (yes : missed today finalDay o last day = some true) :
    elapsed today finalDay last = true ∧ observedDay o last = true ∧
      ∀ d, day = some d → last < d := by
  unfold missed at yes
  split at yes
  · contradiction
  rename_i late
  split at yes
  · contradiction
  rename_i expired
  split at yes
  · rename_i completeTime
    refine ⟨by simpa using expired, completeTime, ?_⟩
    rintro d rfl
    simp [Option.any] at late
    exact late
  · contradiction

theorem callBound {h : History} {p : Premises} {r : Report} {x : Position} {n : Money}
    (ok : evaluate h p = .ok r) (side : x = r.original ∨ x = r.incoming)
    (value : x.maximum = some n) (positive : 0 < n) :
    x.cover.value = some true ∧
    ∃ s u m k, r.contract = some s ∧ p.used = some u ∧ p.remaining = some m ∧
      x.covered = some k ∧ n ≤ k ∧ n ≤ m ∧ n + u ≤ s.limit := by
  have mv : maximum x.access x.covered x.remedies.base = some n := by
    obtain ⟨v,_,rfl⟩ := evaluated ok
    rcases side with rfl | rfl <;> exact value
  obtain ⟨k,hk,le⟩ := maximumBound mv positive
  obtain ⟨yes,s,u,m,hs,hu,hm,_,_,bound,cap⟩ :=
    amountBound ok side hk (Nat.lt_of_lt_of_le positive le)
  exact ⟨yes,s,u,m,k,hs,hu,hm,hk,le,Nat.le_trans le bound,
         Nat.le_trans (Nat.add_le_add_right le u) cap⟩

theorem noIncomingCallWithoutConsent {h : History} {p : Premises} {r : Report} {n : Money}
    (ok : evaluate h p = .ok r) (value : r.incoming.maximum = some n) (positive : 0 < n) :
    ∃ s a k left e, r.contract = some s ∧ p.transfer = .effective a k left ∧ e ∈ visible h ∧
      e.fact = .coverageConsent s.issued.id a h.terms.incoming := by
  have yes := (callBound ok (Or.inr rfl) value positive).1
  obtain ⟨_,s,a,k,left,e,hs,ht,_,_,hc⟩ := noSubstitution ok yes
  exact ⟨s,a,k,left,e,hs,ht,hc⟩

theorem fullBarrier (basis : Option Bool) (o b : Extent) (bar : Option Bool)
    (obstruction : o = .full ∨ b = .full ∨ bar = some true) :
    (gate .together basis (obstacle o b bar)).value = some false := by
  have blocked : obstacle o b bar = .barred := by
    rcases obstruction with rfl | rfl | rfl <;> simp [obstacle]
  rw [blocked]
  unfold gate
  split <;> rfl

theorem noRetroactiveAnswer (today last delivered : Day) (endOfDay : Bool)
    (o : Observation) (late : last < delivered) :
    missed today endOfDay o last (some delivered) = missed today endOfDay o last none := by
  simp [missed,Option.any,Nat.not_le_of_lt late]

theorem noNegativeWithoutWindow {today : Day} {p : Premises} {v : Frame} {answer : Option Event}
    (negative : (afterNotice today p v answer).valid = some false) :
    ∃ d, v.consentBy = some d ∧ elapsed today p.endOfDay d.last = true ∧
      observedDay p.observed d.last = true := by
  unfold afterNotice at negative
  split at negative
  · contradiction
  split at negative
  · contradiction
  rename_i d hd
  split at negative
  · split at negative <;> contradiction
  split at negative
  · contradiction
  rename_i elapsedTime
  split at negative
  · contradiction
  rename_i watched
  exact ⟨d, hd, by simpa using elapsedTime, by simpa using watched⟩

theorem amountBoundIncludingZero {h : History} {p : Premises} {r : Report} {x : Position}
    {n u m : Money} {s : Contract}
    (ok : evaluate h p = .ok r) (side : x = r.original ∨ x = r.incoming)
    (value : x.covered = some n) (contract : r.contract = some s)
    (rest : p.remaining = some m) (used : p.used = some u) :
    n ≤ m ∧ n ≤ s.limit - u := by
  cases Nat.eq_zero_or_pos n with
  | inl hz => subst n; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | inr positive =>
    obtain ⟨_,a,y,z,ha,hy,hz,_,_,le,bound⟩ := amountBound ok side value positive
    have es := Option.some.inj (ha.symm.trans contract)
    have eu := Option.some.inj (hy.symm.trans used)
    have em := Option.some.inj (hz.symm.trans rest)
    subst a; subst y; subst z
    exact ⟨le,Nat.le_sub_of_add_le bound⟩

end Life.Surety
