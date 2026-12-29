import Story




set_option autoImplicit false

namespace Life.Ledger

inductive Role where
  | original | incoming | surety
  deriving Repr, DecidableEq


inductive Pool where
  | credited | excess
  deriving Repr, DecidableEq



inductive Path where
  | equalPair
  | agreedShare (own : Money)
  | agreedSubstitute (amount : Money)
  | incomingRight (forOriginal : Money) (fullOnly : Bool)
  | suretyRight
  | refund
  | repeatRegress
  deriving Repr, DecidableEq

def Path.pool : Path → Pool
  | .refund | .repeatRegress => .excess
  | _ => .credited

inductive Gap where
  | chooseBasis | noSource | noExpense | notSoleFull | differentBearer
  | indivisible | tooFew | wrongRole | outsideScope | aboveCost
  | incompatible | noExcess
  deriving Repr, DecidableEq

inductive Issue where
  | incomplete (through : Option Day) (needed : Day)
  | indistinctParties | notOpened
  | foreignDebt (id : EventId) | future (id : EventId)
  | repeated (id : EventId) | conflicting (id : EventId)
  | outOfOrder (id : EventId) | secondOpening (id : EventId)
  | unknown (id : EventId) (why : String)
  | noMotive (id : EventId) | zeroAmount (id : EventId)
  | wrongPersons (id : EventId) | wrongKind (id : EventId)
  | unmatchedOffset (id : EventId) (amount remaining : Money)
  | disputedRecovery (id source : EventId) (gap : Gap)
  | recoveryOverrun (id source : EventId) (amount room : Money)
  deriving Repr, DecidableEq


inductive Flow where
  | unchanged
  | cash (role : Role) (bearer : Person) (why : String)
  | offset (against declarant : Person) (why : String)
  | reimbursement (source : EventId) (path : Path) (bearer : Person) (why : String)
  | other (bearer : Person) (why : String)
  deriving Repr, DecidableEq

structure Line where
  event : Event
  prior : Money
  flow : Flow
  deriving Repr, DecidableEq

namespace Line

def amount (l : Line) : Money :=
  match l.event.fact with
  | .paid _ _ _ x | .offsetApplied _ x => x
  | _ => 0

def bearer (l : Line) : Option Person :=
  match l.flow with
  | .unchanged => none
  | .cash _ p _ | .offset p _ _ | .reimbursement _ _ p _ | .other p _ => some p

def motive (l : Line) : Option String :=
  match l.flow with
  | .unchanged => none
  | .cash _ _ s | .offset _ _ s | .reimbursement _ _ _ s | .other _ s => some s

def cash (l : Line) : Money :=
  match l.flow with
  | .cash .. => l.amount
  | _ => 0


def offset (l : Line) : Money :=
  match l.flow with
  | .offset .. => min l.prior l.amount
  | _ => 0

def received (l : Line) : Money := l.cash + l.offset
def credited (l : Line) : Money := min l.prior l.received
def excess (l : Line) : Money := l.received - l.prior
def remaining (l : Line) : Money := l.prior - l.received

def cost (l : Line) (i : EventId) (p : Pool) : Money :=
  if l.event.id = i then
    match p with
    | .credited => l.credited
    | .excess => l.excess
  else 0

def reimbursed (l : Line) (i : EventId) (p : Pool) : Money :=
  match l.flow with
  | .reimbursement j path _ _ => if (j, path.pool) = (i, p) then l.amount else 0
  | _ => 0

def compatible (l : Line) (i : EventId) (path : Path) : Bool :=
  match l.flow with
  | .reimbursement j old _ _ => j != i || old.pool != path.pool || old == path
  | _ => true

end Line

def total (f : Line → Money) : List Line → Money
  | [] => 0
  | l :: ls => f l + total f ls

structure Book where
  terms : Terms
  remaining : Money
  entries : List Line
  deriving Repr, DecidableEq

namespace Book

def initial (t : Terms) : Book := ⟨t, t.principal, []⟩
def events (b : Book) : List Event := b.entries.map Line.event
def ids (b : Book) : List EventId := b.events.map Event.id
def cash (b : Book) : Money := total Line.cash b.entries
def offset (b : Book) : Money := total Line.offset b.entries
def received (b : Book) : Money := total Line.received b.entries
def credited (b : Book) : Money := total Line.credited b.entries
def excess (b : Book) : Money := total Line.excess b.entries

def cost (b : Book) (i : EventId) (p : Pool) : Money :=
  total (fun l => l.cost i p) b.entries

def reimbursed (b : Book) (i : EventId) (p : Pool) : Money :=
  total (fun l => l.reimbursed i p) b.entries

def lookup (b : Book) (i : EventId) : Option Line :=
  b.entries.find? (fun l => l.event.id == i)

def post (b : Book) (e : Event) (f : Flow) : Book :=
  let l : Line := ⟨e, b.remaining, f⟩
  ⟨b.terms, l.remaining, b.entries ++ [l]⟩

end Book



structure Split where
  own : Money
  others : Money
  deriving Repr, DecidableEq

def equalShares (amount count : Nat) : Except Gap Split :=
  if count < 2 then .error .tooFew
  else if amount % count = 0 then .ok ⟨amount / count, amount - amount / count⟩
  else .error .indivisible

structure Claim where
  source : EventId
  path : Path
  holder : Person
  debtor : Person
  limit : Money
  recovered : Money
  deriving Repr, DecidableEq

def Claim.due (c : Claim) : Money := c.limit - c.recovered

def debtorRole (t : Terms) (p : Person) : Bool :=
  p == t.original || p == t.incoming

def known (t : Terms) (p : Person) : Bool :=
  debtorRole t p || p == t.surety || p == t.creditor

def roleOf (t : Terms) (p : Person) : Option Role :=
  if p = t.original then some .original
  else if p = t.incoming then some .incoming
  else if p = t.surety then some .surety
  else none


def attribution (l : Line) : Option (Person × Person) :=
  match l.event.fact with
  | .paid payer _ whom _ => some (payer, whom)
  | .offsetApplied who _ => some (who, who)
  | _ => none




def entitlement (t : Terms) (b : Book) (l : Line) (path : Path) :
    Except Gap (Person × Money) := do
  let some (payer, whom) := attribution l | throw Gap.noExpense
  let some holder := l.bearer | throw Gap.noExpense
  let x := l.credited
  let full := b.remaining == 0 && b.credited == x
  let other := if payer = t.original then t.incoming else t.original
  if path.pool = .excess then
    if l.excess = 0 then throw Gap.noExcess
  else
    if x = 0 then throw Gap.noExpense
  if path != .refund && holder != payer then throw Gap.differentBearer
  match path with
  | .equalPair =>
    if !debtorRole t payer then throw Gap.wrongRole
    if !full then throw Gap.notSoleFull
    let split ← equalShares x 2
    return (other, split.others)
  | .agreedShare own =>
    if !debtorRole t payer then throw Gap.wrongRole
    if !full then throw Gap.notSoleFull
    if own > x then throw Gap.aboveCost
    return (other, x - own)
  | .agreedSubstitute amount =>
    if !debtorRole t payer then throw Gap.wrongRole
    if amount > x then throw Gap.aboveCost
    return (other, amount)
  | .incomingRight part fullOnly =>
    if payer != t.incoming || whom != t.original || !t.business then throw Gap.outsideScope
    if fullOnly && !full then throw Gap.notSoleFull
    if part > x then throw Gap.aboveCost
    return (t.original, part)
  | .suretyRight =>
    if payer != t.surety then throw Gap.wrongRole
    return (whom, x)
  | .refund => return (t.creditor, l.excess)
  | .repeatRegress =>
    if payer != t.surety || l.prior != 0 then throw Gap.outsideScope
    return (whom, l.excess)

def review (b : Book) (ref : EventId) (selection : Option Path) :
    Except Gap Claim := do
  let some path := selection | throw Gap.chooseBasis
  let some l := b.lookup ref | throw Gap.noSource
  let some holder := l.bearer | throw Gap.noExpense
  let (debtor, limit) ← entitlement b.terms b l path
  if !b.entries.all (fun row => row.compatible ref path) then throw Gap.incompatible
  let recovered := b.reimbursed ref path.pool
  if recovered > limit then throw Gap.aboveCost
  return ⟨ref, path, holder, debtor, limit, recovered⟩




inductive Decision where
  | cash (bearer : Person) (why : String)
  | offset (declarant : Person) (why : String)
  | reimburse (source : EventId) (path : Path) (bearer : Person) (why : String)
  | other (bearer : Person) (why : String)
  | unknown (why : String)
  deriving Repr, DecidableEq

abbrev Qualifier := History → Book → Event → Decision

structure Assumptions where
  observedThrough : Option Day
  qualify : Qualifier

def priorHistory (t : Terms) (b : Book) (e : Event) : History :=
  ⟨t, e.day, b.events⟩

def classifyPayment (t : Terms) (b : Book) (e : Event)
    (payer payee whom amount : Nat) (d : Decision) : Except Issue Flow := do
  if amount = 0 then throw (Issue.zeroAmount e.id)
  if !known t payer || !known t payee || !known t whom || payer == payee then
    throw (Issue.wrongPersons e.id)
  match d with
  | .cash holder reason =>
    let some role := roleOf t payer | throw (Issue.wrongPersons e.id)
    if payee != t.creditor || !debtorRole t whom || !known t holder || holder == t.creditor then
      throw (Issue.wrongPersons e.id)
    return .cash role holder reason
  | .reimburse ref path holder reason =>
    match review b ref (some path) with
    | .error gap => throw (Issue.disputedRecovery e.id ref gap)
    | .ok c =>
      if payer != c.debtor || payee != c.holder || !known t holder || whom != payer then
        throw (Issue.wrongPersons e.id)
      if amount > c.due then throw (Issue.recoveryOverrun e.id ref amount c.due)
      return .reimbursement ref path holder reason
  | .other holder reason =>
    if !known t holder then throw (Issue.wrongPersons e.id)
    return .other holder reason
  | .unknown why => throw (Issue.unknown e.id why)
  | .offset .. => throw (Issue.wrongKind e.id)

def classifyOffset (t : Terms) (b : Book) (e : Event) (against : Person) (x : Money)
    (d : Decision) : Except Issue Flow := do
  if x = 0 then throw (Issue.zeroAmount e.id)
  if !debtorRole t against then throw (Issue.wrongPersons e.id)
  match d with
  | .offset declarant reason =>
    if declarant != t.creditor && declarant != against then throw (Issue.wrongPersons e.id)
    if x > b.remaining then throw (Issue.unmatchedOffset e.id x b.remaining)
    return .offset against declarant reason
  | .unknown why => throw (Issue.unknown e.id why)
  | _ => throw (Issue.wrongKind e.id)

def classify (t : Terms) (q : Qualifier) (b : Book) (e : Event) : Except Issue Flow :=
  match e.fact with
  | .paid payer payee whom x =>
    classifyPayment t b e payer payee whom x (q (priorHistory t b e) b e)
  | .offsetApplied against x =>
    classifyOffset t b e against x (q (priorHistory t b e) b e)
  | _ => .ok .unchanged


def gate (b : Book) (e : Event) : Option Issue :=
  if e.id ∈ b.ids then
    if e ∈ b.events then some (.repeated e.id) else some (.conflicting e.id)
  else if b.entries.isEmpty then
    if e.fact = .opened then none else some .notOpened
  else if e.fact = .opened then some (.secondOpening e.id)
  else if b.events.all (fun earlier => before earlier e) then none
  else some (.outOfOrder e.id)

def checkFlow (b : Book) (l : Line) : Option Issue :=
  if l.motive = some "" then some (.noMotive l.event.id)
  else match l.flow with
    | .reimbursement ref path _ _ =>
      let room := b.cost ref path.pool - b.reimbursed ref path.pool
      if l.amount ≤ room then none
      else some (.recoveryOverrun l.event.id ref l.amount room)
    | _ => none

def step (t : Terms) (q : Qualifier) (b : Book) (e : Event) : Except Issue Book :=
  match gate b e with
  | some err => .error err
  | none =>
    match classify t q b e with
    | .error err => .error err
    | .ok f =>
      match checkFlow b ⟨e, b.remaining, f⟩ with
      | some err => .error err
      | none => .ok (b.post e f)

def run (t : Terms) (q : Qualifier) (b : Book) : List Event → Except Issue Book
  | [] => .ok b
  | e :: es =>
    match step t q b e with
    | .error err => .error err
    | .ok b' => run t q b' es

def distinct (t : Terms) : Bool :=
  t.creditor != t.original && t.creditor != t.incoming && t.creditor != t.surety &&
  t.original != t.incoming && t.original != t.surety && t.incoming != t.surety

def checkSlice (h : History) (through : Option Day) : Option Issue :=
  if !distinct h.terms then some .indistinctParties
  else if !(through.any (fun d => h.asOf ≤ d)) then some (.incomplete through h.asOf)
  else if h.events.isEmpty then some .notOpened
  else match h.events.find? (fun e => e.debt != h.terms.debt || h.asOf < e.day) with
    | some e => if e.debt != h.terms.debt then some (.foreignDebt e.id) else some (.future e.id)
    | none => none

def evaluate (h : History) (a : Assumptions) : Except Issue Book :=
  match checkSlice h a.observedThrough with
  | some err => .error err
  | none => run h.terms a.qualify (.initial h.terms) h.events





theorem total_append (f : Line → Money) (xs ys : List Line) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons l ls ih => simp [total, ih, Nat.add_assoc]

theorem events_post (b : Book) (e : Event) (f : Flow) :
    (b.post e f).events = b.events ++ [e] := by
  simp [Book.post, Book.events, List.map_append]

theorem ids_post (b : Book) (e : Event) (f : Flow) :
    (b.post e f).ids = b.ids ++ [e.id] := by
  simp [Book.ids, events_post, List.map_append]

def occurrences (i : EventId) : List EventId → Nat
  | [] => 0
  | j :: js => (if j = i then 1 else 0) + occurrences i js

theorem occurrences_append (i : EventId) (as bs : List EventId) :
    occurrences i (as ++ bs) = occurrences i as + occurrences i bs := by
  induction as with
  | nil => simp [occurrences]
  | cons j js ih => simp [occurrences, ih, Nat.add_assoc]

theorem occurrences_pos (i : EventId) (xs : List EventId) :
    0 < occurrences i xs ↔ i ∈ xs := by
  induction xs with
  | nil => simp [occurrences]
  | cons j js ih =>
    simp only [occurrences, List.mem_cons, ← ih]
    by_cases h : j = i
    · subst j; simp; omega
    · simp [h, Ne.symm h]

structure Balanced (principal : Money) (b : Book) : Prop where
  allocation : b.remaining + b.credited = principal
  receipts : b.cash + b.offset = b.received
  partition : b.credited + b.excess = b.received
  exactRemaining : b.remaining = principal - b.received

def Once (b : Book) : Prop := ∀ i, occurrences i b.ids ≤ 1

def WithinCost (b : Book) : Prop :=
  ∀ i p, b.reimbursed i p ≤ b.cost i p

structure Sound (principal : Money) (b : Book) : Prop where
  balance : Balanced principal b
  once : Once b
  within : WithinCost b

theorem initial_sound (t : Terms) : Sound t.principal (.initial t) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro _; exact Nat.zero_le _
  · intro _ _; exact Nat.le_refl 0

theorem line_bounds (l : Line) :
    l.credited + l.remaining = l.prior ∧ l.credited + l.excess = l.received ∧
    l.credited ≤ l.amount ∧ l.excess ≤ l.cash ∧
    (0 < l.excess ↔ l.prior < l.cash) := by
  unfold Line.credited Line.excess Line.remaining Line.received Line.cash Line.offset
  cases l.flow <;> simp only [Money] <;> omega

theorem post_balance {P : Money} {b : Book} (h : Balanced P b) (e : Event) (f : Flow) :
    Balanced P (b.post e f) := by
  let l : Line := ⟨e, b.remaining, f⟩
  have hb := line_bounds l
  have hp : l.prior = b.remaining := rfl
  have hr : l.remaining = b.remaining - l.received := rfl
  have hc : l.received = l.cash + l.offset := rfl
  rcases h with ⟨h1, h2, h3, h4⟩
  constructor <;>
    simp only [Book.post, Book.credited, Book.cash, Book.offset, Book.excess,
      Book.received, Money, l, total_append, total, Nat.add_zero] at * <;> omega

theorem post_once {b : Book} (h : Once b) (e : Event) (f : Flow)
    (fresh : e.id ∉ b.ids) : Once (b.post e f) := by
  intro i
  rw [ids_post, occurrences_append]
  have le := h i
  by_cases he : e.id = i
  · subst i
    have absent := mt (occurrences_pos e.id b.ids).mp fresh
    simp [occurrences]; omega
  · simpa [occurrences, he] using le

theorem allowed_reimbursement (b : Book) (l : Line) (hc : checkFlow b l = none)
    (i : EventId) (p : Pool) :
    l.reimbursed i p ≤ b.cost i p - b.reimbursed i p := by
  unfold checkFlow at hc
  split at hc
  · contradiction
  · unfold Line.reimbursed
    cases he : l.flow <;> simp only [he] at hc ⊢ <;> try exact Nat.zero_le _
    case reimbursement ref path holder reason =>
      split
      · next h =>
        have hh := Prod.mk.inj h
        rcases hh with ⟨rfl, rfl⟩
        split at hc
        · assumption
        · contradiction
      · exact Nat.zero_le _

theorem post_within {b : Book} (h : WithinCost b) (e : Event) (f : Flow)
    (hc : checkFlow b ⟨e, b.remaining, f⟩ = none) : WithinCost (b.post e f) := by
  intro i p
  have h1 := h i p
  have h2 := allowed_reimbursement _ _ hc i p
  simp only [Money, Book.cost, Book.reimbursed, Book.post, total_append, total, Nat.add_zero] at *
  omega

theorem step_ok {t : Terms} {q : Qualifier} {b b' : Book} {e : Event}
    (ok : step t q b e = .ok b') :
    e.id ∉ b.ids ∧ ∃ f, classify t q b e = .ok f ∧
      checkFlow b ⟨e, b.remaining, f⟩ = none ∧ b' = b.post e f := by
  unfold step at ok
  split at ok
  · contradiction
  · next hg =>
    have fresh : e.id ∉ b.ids := by
      intro inside
      simp only [gate, if_pos inside] at hg
      split at hg <;> contradiction
    split at ok
    · contradiction
    · next f hf =>
      split at ok
      · contradiction
      · next hc => exact ⟨fresh, f, hf, hc, (Except.ok.inj ok).symm⟩

theorem run_sound {t : Terms} {q : Qualifier} {b b' : Book} {es : List Event}
    (start : Sound t.principal b) (ok : run t q b es = .ok b') :
    Sound t.principal b' ∧ b'.events = b.events ++ es := by
  induction es generalizing b with
  | nil =>
    simp only [run, Except.ok.injEq] at ok
    subst b'
    exact ⟨start, (List.append_nil _).symm⟩
  | cons e es ih =>
    rw [run] at ok
    split at ok
    · contradiction
    · next b1 first =>
      obtain ⟨fresh, f, _, check, rfl⟩ := step_ok first
      have nextSound : Sound t.principal (b.post e f) :=
        ⟨post_balance start.balance _ _, post_once start.once _ _ fresh,
         post_within start.within _ _ check⟩
      obtain ⟨last, trace⟩ := ih nextSound ok
      exact ⟨last, by simpa [events_post, List.append_assoc] using trace⟩

theorem evaluate_run {h : History} {a : Assumptions} {b : Book}
    (ok : evaluate h a = .ok b) :
    run h.terms a.qualify (.initial h.terms) h.events = .ok b := by
  unfold evaluate at ok
  split at ok
  · contradiction
  · assumption

theorem run_terms {t : Terms} {q : Qualifier} {u v : Book} {es : List Event}
    (ok : run t q u es = .ok v) : v.terms = u.terms := by
  induction es generalizing u with
  | nil =>
    rw [run] at ok
    rw [Except.ok.inj ok]
  | cons e es ih =>
    rw [run] at ok
    split at ok
    · contradiction
    · next mid first =>
      obtain ⟨_, f, _, _, rfl⟩ := step_ok first
      exact ih (u := u.post e f) ok

theorem fixed_terms {h : History} {a : Assumptions} {b : Book}
    (ok : evaluate h a = .ok b) : b.terms = h.terms :=
  run_terms (evaluate_run ok)

theorem evaluate_sound {h : History} {a : Assumptions} {b : Book}
    (ok : evaluate h a = .ok b) :
    Sound h.terms.principal b ∧ b.events = h.events :=
  run_sound (initial_sound _) (evaluate_run ok)

theorem balance {h : History} {a : Assumptions} {b : Book}
    (ok : evaluate h a = .ok b) :
    b.remaining + b.credited = h.terms.principal ∧
    b.credited + b.excess = b.cash + b.offset ∧
    b.remaining = h.terms.principal - (b.cash + b.offset) ∧
    b.excess = b.cash + b.offset - h.terms.principal := by
  rcases (evaluate_sound ok).1.balance with ⟨u, v, w, x⟩
  simp only [Money] at *
  omega

theorem full_iff {h : History} {a : Assumptions} {b : Book}
    (ok : evaluate h a = .ok b) :
    b.remaining = 0 ↔ h.terms.principal ≤ b.cash + b.offset := by
  have := balance ok
  simp only [Money] at *
  omega

theorem overpayment {h : History} {a : Assumptions} {b : Book}
    (ok : evaluate h a = .ok b) :
    (0 < b.excess ↔ h.terms.principal < b.cash + b.offset) ∧
    (0 < b.excess → b.remaining = 0) ∧ b.credited ≤ h.terms.principal ∧
    b.excess ≤ b.cash := by
  have hbal := balance ok
  have he : b.excess ≤ b.cash := by
    unfold Book.excess Book.cash
    generalize b.entries = ls
    induction ls with
    | nil => exact Nat.le_refl _
    | cons l ls ih => exact Nat.add_le_add (line_bounds l).2.2.2.1 ih
  simp only [Money] at *
  omega

theorem exactly_once {h : History} {a : Assumptions} {b : Book}
    (ok : evaluate h a = .ok b) (i : EventId) :
    b.ids = h.events.map Event.id ∧
    occurrences i b.ids = if i ∈ h.events.map Event.id then 1 else 0 := by
  obtain ⟨hs, trace⟩ := evaluate_sound ok
  have ids : b.ids = h.events.map Event.id := by rw [Book.ids, trace]
  have h1 := hs.once i
  refine ⟨ids, ?_⟩
  rw [← ids]
  have hi := occurrences_pos i b.ids
  split
  · next hm => have := hi.mpr hm; omega
  · next hn => have := mt hi.mp hn; omega


theorem repeated_id_rejected {h : History} {a : Assumptions} {b : Book}
    {xs ys zs : List Event} {e e' : Event}
    (shape : h.events = xs ++ e :: (ys ++ e' :: zs)) (same : e'.id = e.id) :
    evaluate h a ≠ .ok b := by
  intro ok
  obtain ⟨hs, ht⟩ := evaluate_sound ok
  have limit := hs.once e.id
  simp only [Book.ids, ht, shape, List.map_append, List.map_cons,
    occurrences_append, occurrences, same, ite_true] at limit
  omega

theorem locate_line {l : Line} {ls : List Line} (mem : l ∈ ls) :
    ∃ left right, ls = left ++ l :: right := by
  induction ls with
  | nil => exact False.elim (List.not_mem_nil _ mem)
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨[], _, rfl⟩
    · obtain ⟨left, right, rfl⟩ := ih rest
      exact ⟨head :: left, right, rfl⟩

theorem absent_cost (i : EventId) (p : Pool) (ls : List Line)
    (absent : occurrences i ((ls.map Line.event).map Event.id) = 0) :
    total (fun l => l.cost i p) ls = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, occurrences] at absent
    have ne : l.event.id ≠ i := by
      intro e
      rw [if_pos e] at absent
      omega
    rw [if_neg ne] at absent
    simp only [total, Line.cost, if_neg ne, Nat.zero_add]
    exact ih (by simpa using absent)


theorem one_credit {h : History} {a : Assumptions} {b : Book} {l : Line}
    (ok : evaluate h a = .ok b) (mem : l ∈ b.entries) (p : Pool) :
    b.cost l.event.id p = l.cost l.event.id p := by
  obtain ⟨left, right, pos⟩ := locate_line mem
  have once := (evaluate_sound ok).1.once l.event.id
  simp only [Book.ids, Book.events, pos, List.map_append, List.map_cons,
    occurrences_append, occurrences, ite_true] at once
  have hl := absent_cost l.event.id p left (by omega)
  have hr := absent_cost l.event.id p right (by omega)
  simp only [Book.cost, pos, total_append, total, hl, hr, Nat.zero_add, Nat.add_zero]

theorem recovery_bound {h : History} {a : Assumptions} {b : Book} {l : Line}
    (ok : evaluate h a = .ok b) (mem : l ∈ b.entries) :
    b.reimbursed l.event.id .credited ≤ l.credited ∧
    b.reimbursed l.event.id .excess ≤ l.excess ∧
    b.reimbursed l.event.id .credited + b.reimbursed l.event.id .excess ≤ l.received := by
  have ha := (evaluate_sound ok).1.within l.event.id .credited
  have he := (evaluate_sound ok).1.within l.event.id .excess
  rw [one_credit ok mem] at ha he
  simp only [Line.cost, ite_true] at ha he
  exact ⟨ha, he, Nat.le_trans (Nat.add_le_add ha he) (Nat.le_of_eq (line_bounds l).2.1)⟩

theorem run_append (t : Terms) (q : Qualifier) (b : Book) (xs ys : List Event) :
    run t q b (xs ++ ys) =
      match run t q b xs with
      | .ok mid => run t q mid ys
      | .error err => .error err := by
  induction xs generalizing b with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, run]
    split
    · rfl
    · exact ih _

theorem extension {h k : History} {q : Qualifier} {d₁ d₂ : Option Day}
    {u v : Book} {more : List Event}
    (terms : k.terms = h.terms) (es : k.events = h.events ++ more)
    (earlier : evaluate h ⟨d₁, q⟩ = .ok u) (later : evaluate k ⟨d₂, q⟩ = .ok v) :
    run h.terms q u more = .ok v := by
  have h1 := evaluate_run earlier
  have h2 := evaluate_run later
  simp only [terms, es, run_append, h1] at h2
  exact h2

theorem run_mono {t : Terms} {q : Qualifier} {u v : Book} {es : List Event}
    (ok : run t q u es = .ok v) :
    v.remaining ≤ u.remaining ∧ ∃ extra, v.entries = u.entries ++ extra := by
  induction es generalizing u with
  | nil =>
    rw [run] at ok
    have eq := Except.ok.inj ok
    subst v
    exact ⟨Nat.le_refl _, [], (List.append_nil _).symm⟩
  | cons e es ih =>
    rw [run] at ok
    split at ok
    · contradiction
    · next mid first =>
      obtain ⟨_, f, _, _, rfl⟩ := step_ok first
      obtain ⟨le, extra, he⟩ := ih ok
      refine ⟨Nat.le_trans le (Nat.sub_le _ _), ⟨⟨e, u.remaining, f⟩ :: extra, ?_⟩⟩
      simpa [Book.post, List.append_assoc] using he

theorem monotone {h k : History} {q : Qualifier} {d₁ d₂ : Option Day}
    {u v : Book} {more : List Event}
    (terms : k.terms = h.terms) (es : k.events = h.events ++ more)
    (earlier : evaluate h ⟨d₁, q⟩ = .ok u) (later : evaluate k ⟨d₂, q⟩ = .ok v) :
    v.remaining ≤ u.remaining ∧ (u.remaining = 0 → v.remaining = 0) ∧
    ∃ extra, v.entries = u.entries ++ extra := by
  obtain ⟨le, trace⟩ := run_mono (extension terms es earlier later)
  exact ⟨le, fun h0 => Nat.eq_zero_of_le_zero (h0 ▸ le), trace⟩

theorem next_event {h k : History} {q : Qualifier} {d₁ d₂ : Option Day}
    {u v : Book} {e : Event}
    (terms : k.terms = h.terms) (es : k.events = h.events ++ [e])
    (earlier : evaluate h ⟨d₁, q⟩ = .ok u) (later : evaluate k ⟨d₂, q⟩ = .ok v) :
    step h.terms q u e = .ok v ∧ priorHistory h.terms u e = ⟨h.terms, e.day, h.events⟩ := by
  have one := extension terms es earlier later
  constructor
  · rw [run] at one
    split at one
    · contradiction
    · next mid hmid =>
      rw [run] at one
      rw [hmid, Except.ok.inj one]
  · rw [priorHistory, (evaluate_sound earlier).2]

theorem cash_step {t : Terms} {q : Qualifier} {u v : Book} {e : Event}
    {payer payee whom holder : Person} {x : Money} {s : String}
    (ok : step t q u e = .ok v) (ep : e.fact = .paid payer payee whom x)
    (dq : q (priorHistory t u e) u e = .cash holder s) :
    v.remaining = u.remaining - x ∧ v.cash = u.cash + x ∧
    v.credited = u.credited + min u.remaining x ∧ v.excess = u.excess + (x - u.remaining) := by
  obtain ⟨_, f, c, _, rfl⟩ := step_ok ok
  simp only [classify, ep, dq, classifyPayment, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at c
  repeat' first | contradiction | split at c
  cases Except.ok.inj c
  simp [Book.post, Book.cash, Book.credited, Book.excess, total_append, total,
    Line.remaining, Line.credited, Line.excess, Line.received, Line.cash, Line.offset,
    Line.amount, ep]



theorem partial_other {h k : History} {q : Qualifier} {d₁ d₂ : Option Day}
    {u v : Book} {e : Event} {payer whom holder : Person} {x : Money} {s : String}
    (terms : k.terms = h.terms) (es : k.events = h.events ++ [e])
    (earlier : evaluate h ⟨d₁, q⟩ = .ok u) (later : evaluate k ⟨d₂, q⟩ = .ok v)
    (ep : e.fact = .paid payer h.terms.creditor whom x)
    (dq : q ⟨h.terms, e.day, h.events⟩ u e = .cash holder s)
    (positive : 0 < x) (partialAmount : x < u.remaining) :
    v.remaining + x = u.remaining ∧ 0 < v.remaining ∧ v.remaining < u.remaining ∧
    v.credited = u.credited + x ∧ v.excess = u.excess := by
  obtain ⟨hs, hp⟩ := next_event terms es earlier later
  rw [← hp] at dq
  have change := cash_step hs ep dq
  simp only [Money] at *
  omega

theorem offset_step {t : Terms} {q : Qualifier} {u v : Book} {e : Event}
    {against declarant : Person} {x : Money} {s : String}
    (ok : step t q u e = .ok v) (ep : e.fact = .offsetApplied against x)
    (dq : q (priorHistory t u e) u e = .offset declarant s) :
    x ≤ u.remaining ∧ v.remaining + x = u.remaining ∧
    v.offset = u.offset + x ∧ v.cash = u.cash ∧ v.excess = u.excess := by
  obtain ⟨_, f, c, _, rfl⟩ := step_ok ok
  simp only [classify, ep, dq, classifyOffset, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at c
  repeat' first | contradiction | split at c
  cases Except.ok.inj c
  simp only [Book.post, Book.offset, Book.cash, Book.excess, total_append, total,
    Line.remaining, Line.excess, Line.received, Line.cash, Line.offset, Line.amount, ep,
    Money] at *
  omega

theorem nonmonetary_step {t : Terms} {q : Qualifier} {u v : Book} {e : Event}
    (ok : step t q u e = .ok v)
    (noPay : ∀ p r w x, e.fact ≠ .paid p r w x)
    (noOffset : ∀ p x, e.fact ≠ .offsetApplied p x) :
    v.remaining = u.remaining ∧ v.received = u.received ∧ v.excess = u.excess := by
  obtain ⟨_, f, _, _, rfl⟩ := step_ok ok
  have zero : Line.amount ⟨e, u.remaining, f⟩ = 0 := by
    unfold Line.amount
    cases he : e.fact <;> try rfl
    · exact False.elim (noPay _ _ _ _ he)
    · exact False.elim (noOffset _ _ he)
  cases f <;> simp [Book.post, Book.received, Book.excess, total_append, total,
    Line.remaining, Line.excess, Line.received, Line.cash, Line.offset, zero]

theorem reimbursement_step {t : Terms} {q : Qualifier} {u v : Book} {e : Event}
    {payer payee whom holder : Person} {x : Money} {ref : EventId} {path : Path} {s : String}
    (ok : step t q u e = .ok v) (ep : e.fact = .paid payer payee whom x)
    (dq : q (priorHistory t u e) u e = .reimburse ref path holder s) :
    v.remaining = u.remaining ∧ v.received = u.received ∧ v.excess = u.excess ∧
    v.reimbursed ref path.pool = u.reimbursed ref path.pool + x := by
  obtain ⟨_, f, c, _, rfl⟩ := step_ok ok
  simp only [classify, ep, dq, classifyPayment, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at c
  repeat' first | contradiction | split at c
  cases Except.ok.inj c
  simp [Book.post, Book.received, Book.excess, Book.reimbursed, total_append, total,
    Line.remaining, Line.excess, Line.received, Line.cash, Line.offset, Line.reimbursed,
    Line.amount, ep]



theorem full_payment {t : Terms} {q : Qualifier} {u v w : Book} {e : Event}
    {payer payee whom holder : Person} {x : Money} {s : String} {tail : List Event}
    (ok : step t q u e = .ok v) (ep : e.fact = .paid payer payee whom x)
    (dq : q (priorHistory t u e) u e = .cash holder s)
    (paid : u.remaining ≤ x) (continued : run t q v tail = .ok w) :
    v.remaining = 0 ∧ w.remaining = 0 ∧ v.excess = u.excess + (x - u.remaining) := by
  have done := cash_step ok ep dq
  have le := (run_mono continued).1
  simp only [Money] at *
  omega

theorem equal_payments {t : Terms} {q : Qualifier} {u v w : Book} {e f : Event}
    {p r d k p' r' d' k' : Person} {x : Money} {s s' : String}
    (one : step t q u e = .ok v) (two : step t q v f = .ok w)
    (first : e.fact = .paid p r d x) (second : f.fact = .paid p' r' d' x)
    (qa : q (priorHistory t u e) u e = .cash k s)
    (qb : q (priorHistory t v f) v f = .cash k' s') :
    e.id ≠ f.id ∧ w.cash = u.cash + 2*x ∧ w.remaining = u.remaining - 2*x ∧
    w.excess = u.excess + (2*x - u.remaining) := by
  have a := cash_step one first qa
  have b := cash_step two second qb
  refine ⟨?_, ?_⟩
  · obtain ⟨_, flow, _, _, ev⟩ := step_ok one
    have fresh := (step_ok two).1
    intro he
    apply fresh
    rw [ev, ids_post, he]
    exact List.mem_append_of_mem_right _ (List.Mem.head _)
  · simp only [Money] at *
    omega

theorem other_step {t : Terms} {q : Qualifier} {u v : Book} {e : Event}
    {payer payee whom holder : Person} {x : Money} {s : String}
    (ok : step t q u e = .ok v) (ep : e.fact = .paid payer payee whom x)
    (dq : q (priorHistory t u e) u e = .other holder s) :
    v.remaining = u.remaining ∧ v.received = u.received ∧ v.excess = u.excess := by
  obtain ⟨_, f, c, _, rfl⟩ := step_ok ok
  simp only [classify, ep, dq, classifyPayment, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at c
  repeat' first | contradiction | split at c
  cases Except.ok.inj c
  simp [Book.post, Book.received, Book.excess, total_append, total,
    Line.remaining, Line.excess, Line.received, Line.cash, Line.offset]

theorem observation_required {h : History} {a : Assumptions} {b : Book}
    (ok : evaluate h a = .ok b) :
    ∃ d, a.observedThrough = some d ∧ h.asOf ≤ d := by
  unfold evaluate at ok
  split at ok
  · contradiction
  · next hc =>
    cases hd : a.observedThrough with
    | none => simp [checkSlice, hd] at hc; split at hc <;> contradiction
    | some d =>
      refine ⟨d, rfl, ?_⟩
      by_cases enough : h.asOf ≤ d
      · exact enough
      · simp [checkSlice, Option.any, hd, enough] at hc
        split at hc <;> contradiction

theorem shares_exact {n count : Nat} {s : Split}
    (ok : equalShares n count = .ok s) :
    2 ≤ count ∧ count * s.own = n ∧
    s.others = (count - 1) * s.own ∧ s.own + s.others = n := by
  unfold equalShares at ok
  split at ok
  · contradiction
  · next hc =>
    split at ok
    · next hm =>
      cases Except.ok.inj ok
      have div := Nat.div_add_mod n count
      rw [hm, Nat.add_zero] at div
      simp only [Nat.mul_sub_right_distrib, div, Nat.one_mul, Money]
      have := Nat.div_le_self n count
      exact ⟨Nat.le_of_not_lt hc, trivial, trivial, Nat.add_sub_of_le this⟩
    · contradiction

theorem odd_open (x : Nat) (odd : x % 2 = 1) :
    equalShares x 2 = .error .indivisible ∧ ¬ ∃ share : Nat, share + share = x := by
  constructor
  · simp [equalShares, odd]
  · rintro ⟨share, eq⟩
    omega

theorem review_sound {b : Book} {i : EventId} {p : Path} {c : Claim}
    (ok : review b i (some p) = .ok c) :
    c.source = i ∧ c.path = p ∧ c.recovered = b.reimbursed i p.pool ∧
    c.due + c.recovered = c.limit ∧
    ∀ l, l ∈ b.entries → l.compatible i p = true := by
  simp only [review, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  cases Except.ok.inj ok
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Claim.due, Money] at *
    omega
  · apply List.all_eq_true.mp
    simp_all



theorem exclusive_path {b : Book} {i : EventId} {p old : Path} {c : Claim}
    {row : Line} {holder : Person} {reason : String}
    (ok : review b i (some p) = .ok c) (mem : row ∈ b.entries)
    (actual : row.flow = .reimbursement i old holder reason)
    (same : old.pool = p.pool) : old = p := by
  have compatible := (review_sound ok).2.2.2.2 row mem
  simpa [Line.compatible, actual, same] using compatible


theorem competing_bases {t : Terms} {b : Book} {l : Line} {n x : Nat}
    (business : t.business = true) (different : t.incoming ≠ t.original)
    (paid : l.event.fact = .paid t.incoming t.creditor t.original x)
    (expense : l.bearer = some t.incoming)
    (complete : b.remaining = 0) (alone : b.credited = l.credited)
    (size : l.credited = 2 * n) (pos : 0 < n) :
    entitlement t b l .equalPair = .ok (t.original, n) ∧
    entitlement t b l (.incomingRight (2*n) true) = .ok (t.original, 2*n) ∧
    l.credited < n + 2*n := by
  have nz : 2 * n ≠ 0 := by omega
  have div : 2 * n / 2 = n := Nat.mul_div_cancel_left n (by decide)
  have mo : 2 * n % 2 = 0 := by omega
  have sub : 2 * n - n = n := by omega
  simp [entitlement, business, different, attribution, paid, expense, complete,
    alone, size, nz, equalShares, div, mo, sub, Path.pool, debtorRole,
    pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  exact Nat.lt_add_of_pos_left pos




def Line.creditedBy (l : Line) (role : Role) : Money :=
  match l.flow with
  | .cash r _ _ => if r = role then l.credited else 0
  | _ => 0

def Book.creditedBy (b : Book) (role : Role) : Money :=
  total (fun l => l.creditedBy role) b.entries

def Book.suretyFor (b : Book) (whom : Person) : Money :=
  total (fun l => match l.event.fact with
    | .paid _ _ d _ => if d = whom then l.creditedBy .surety else 0
    | _ => 0) b.entries

theorem by_role (b : Book) :
    b.credited = b.creditedBy .original + b.creditedBy .incoming +
      b.creditedBy .surety + b.offset := by
  have row : ∀ l : Line, l.credited = l.creditedBy .original + l.creditedBy .incoming +
      l.creditedBy .surety + l.offset := by
    intro l
    unfold Line.creditedBy Line.credited Line.received Line.cash Line.offset
    cases l.flow <;> simp [Money] <;> try omega
    case cash r _ _ => cases r <;> simp [Line.credited, Line.received]
  unfold Book.credited Book.creditedBy Book.offset
  generalize b.entries = ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have h := row l
    simp only [total, Money] at *
    omega



theorem split_at_event {h : History} {a : Assumptions} {b : Book}
    {xs ys : List Event} {e : Event}
    (ok : evaluate h a = .ok b) (whereAt : h.events = xs ++ e :: ys) :
    ∃ u v, run h.terms a.qualify (.initial h.terms) xs = .ok u ∧
      u.events = xs ∧ step h.terms a.qualify u e = .ok v ∧
      run h.terms a.qualify v ys = .ok b := by
  have all := evaluate_run ok
  rw [whereAt, run_append] at all
  split at all
  · next mid left =>
    rw [run] at all
    split at all
    · contradiction
    · next v he => exact ⟨mid, v, left, (run_sound (initial_sound _) left).2, he, all⟩
  · contradiction



theorem payment_once {h : History} {a : Assumptions} {b : Book}
    {xs ys : List Event} {e : Event} {payer payee whom holder : Person}
    {x : Money} {reason : String}
    (ok : evaluate h a = .ok b) (whereAt : h.events = xs ++ e :: ys)
    (paid : e.fact = .paid payer payee whom x)
    (accepted : ∀ u, run h.terms a.qualify (.initial h.terms) xs = .ok u →
      a.qualify ⟨h.terms, e.day, xs⟩ u e = .cash holder reason) :
    ∃ u, run h.terms a.qualify (.initial h.terms) xs = .ok u ∧
      b.cost e.id .credited = min u.remaining x ∧
      b.cost e.id .excess = x - u.remaining ∧
      b.cost e.id .credited + b.cost e.id .excess = x := by
  obtain ⟨u, v, hu, hist, here, rest⟩ := split_at_event ok whereAt
  have answer := accepted u hu
  have dq : a.qualify (priorHistory h.terms u e) u e = .cash holder reason := by
    rw [priorHistory, hist, answer]
  obtain ⟨_, f, hf, _, rfl⟩ := step_ok here
  have cash : ∃ r, f = .cash r holder reason := by
    simp only [classify, paid, dq, classifyPayment, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hf
    repeat' first | contradiction | split at hf
    exact ⟨_, (Except.ok.inj hf).symm⟩
  obtain ⟨r, rfl⟩ := cash
  let l : Line := ⟨e, u.remaining, .cash r holder reason⟩
  have mem : l ∈ b.entries := by
    obtain ⟨more, hm⟩ := (run_mono rest).2
    rw [hm]
    exact List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _ (List.Mem.head _))
  refine ⟨u, hu, ?_⟩
  have credit := one_credit ok mem .credited
  have extra := one_credit ok mem .excess
  simp only [l, Line.cost, ite_true, Line.credited, Line.excess, Line.received,
    Line.cash, Line.offset, Line.amount, paid, Nat.add_zero] at credit extra
  refine ⟨credit, extra, ?_⟩
  rw [credit, extra]
  simp only [Money]
  omega


theorem offset_once {h : History} {a : Assumptions} {b : Book}
    {xs ys : List Event} {e : Event} {against declarant : Person}
    {x : Money} {reason : String}
    (ok : evaluate h a = .ok b) (whereAt : h.events = xs ++ e :: ys)
    (applied : e.fact = .offsetApplied against x)
    (accepted : ∀ u, run h.terms a.qualify (.initial h.terms) xs = .ok u →
      a.qualify ⟨h.terms, e.day, xs⟩ u e = .offset declarant reason) :
    b.cost e.id .credited = x ∧ b.cost e.id .excess = 0 := by
  obtain ⟨u, v, hu, hist, here, rest⟩ := split_at_event ok whereAt
  have answer := accepted u hu
  have dq : a.qualify (priorHistory h.terms u e) u e = .offset declarant reason := by
    rw [priorHistory, hist, answer]
  have le := (offset_step here applied dq).1
  obtain ⟨_, f, hf, _, rfl⟩ := step_ok here
  have found : f = .offset against declarant reason := by
    simp only [classify, applied, dq, classifyOffset, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hf
    repeat' first | contradiction | split at hf
    exact (Except.ok.inj hf).symm
  subst f
  let l : Line := ⟨e, u.remaining, .offset against declarant reason⟩
  have mem : l ∈ b.entries := by
    obtain ⟨more, hm⟩ := (run_mono rest).2
    rw [hm]
    exact List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _ (List.Mem.head _))
  have credit := one_credit ok mem .credited
  have extra := one_credit ok mem .excess
  simp only [l, Line.cost, ite_true, Line.credited, Line.excess, Line.received,
    Line.cash, Line.offset, Line.amount, applied, Nat.zero_add, Nat.min_eq_right le,
    Nat.sub_eq_zero_of_le le] at credit extra
  exact ⟨credit, extra⟩

end Life.Ledger
