import Story



set_option autoImplicit false
namespace Life.Timeline

inductive Role where
  | creditor | original | incoming | surety
  deriving DecidableEq, Repr

inductive Field where
  | recipient | secured | covered | addressee | payer | payee | forWhom | against
  deriving DecidableEq, Repr



inductive Target where
  | agreement | releaseOffer | notice | noticeToSurety | security | demand | reply
  deriving DecidableEq, Repr

structure Link where
  id : EventId
  target : Target
  deriving DecidableEq, Repr


def links : Fact → List Link
  | .noticeSent a _ => [⟨a, .agreement⟩]
  | .noticeReceived n => [⟨n, .notice⟩]
  | .releaseDeclined a _ => [⟨a, .releaseOffer⟩]
  | .coverageConsent s a _ => [⟨s, .security⟩, ⟨a, .agreement⟩]
  | .coverageDeadline s n _ => [⟨s, .security⟩, ⟨n, .noticeToSurety⟩]
  | .demandReceived d | .replyDeadline d _ | .replySent d _ | .remedies d _ _ _ =>
      [⟨d, .demand⟩]
  | .replyReceived r => [⟨r, .reply⟩]
  | .opened | .agreed .. | .creditorConsent | .security .. | .demand ..
  | .paid .. | .offsetApplied .. => []

def matchesTarget (t : Terms) : Target → Fact → Bool
  | .agreement, .agreed .. => true
  | .releaseOffer, .agreed _ _ true => true
  | .notice, .noticeSent .. => true
  | .noticeToSurety, .noticeSent _ p => p == t.surety
  | .security, .security p _ _ => p == t.original
  | .demand, .demand .. => true
  | .reply, .replySent .. => true
  | _, _ => false



inductive Slot where
  | agreement | creditorConsent | security | refusal
  | dispatch (toWhom : Person) | delivered (dispatch : EventId)
  | consent (forWhom : Person) | coverageDeadline
  | receivedDemand (d : EventId) | replyDeadline (d : EventId)
  | sentReply (d : EventId) | receivedReply (r : EventId) | remedies (d : EventId)
  deriving DecidableEq, Repr

def slot : Fact → Option Slot
  | .agreed .. => some .agreement
  | .creditorConsent => some .creditorConsent
  | .security .. => some .security
  | .releaseDeclined .. => some .refusal
  | .noticeSent _ p => some (.dispatch p)
  | .noticeReceived n => some (.delivered n)
  | .coverageConsent _ _ p => some (.consent p)
  | .coverageDeadline .. => some .coverageDeadline
  | .demandReceived d => some (.receivedDemand d)
  | .replyDeadline d _ => some (.replyDeadline d)
  | .replySent d _ => some (.sentReply d)
  | .replyReceived r => some (.receivedReply r)
  | .remedies d .. => some (.remedies d)
  | .opened | .demand .. | .paid .. | .offsetApplied .. => none

inductive Issue where
  | foreignDebt (expected actual : DebtId)
  | duplicateDelivery
  | idConflict (first : Event)
  | expectedOpening | repeatedOpening
  | tiedTime (prior : EventId) | outOfOrder (prior : EventId)
  | repeated (key : Slot) (prior : EventId)
  | wrongPerson (field : Field) (actual : Person)
  | selfPayment (person : Person)
  | lastBeforeEvent (last : Day)
  | selfReference (ref : Link)
  | missing (ref : Link)
  | forward (ref : Link)
  | wrongTarget (ref : Link) (actual : Fact)
  | noPriorSecurity
  | noPriorDemandReceipt (demandId : EventId)
  deriving DecidableEq, Repr

inductive Error where
  | samePerson (first second : Role) (person : Person)
  | emptyBranch (debt : DebtId)
  | atEvent (index : Nat) (event : Event) (issue : Issue)
  | notOpenBy (debt : DebtId) (day : Day)
  deriving DecidableEq, Repr

def roles (t : Terms) : Option Error :=
  if t.creditor = t.original then some (.samePerson .creditor .original t.creditor)
  else if t.creditor = t.incoming then some (.samePerson .creditor .incoming t.creditor)
  else if t.creditor = t.surety then some (.samePerson .creditor .surety t.creditor)
  else if t.original = t.incoming then some (.samePerson .original .incoming t.original)
  else if t.original = t.surety then some (.samePerson .original .surety t.original)
  else if t.incoming = t.surety then some (.samePerson .incoming .surety t.incoming)
  else none

def debtorRole (t : Terms) (p : Person) : Bool := p == t.original || p == t.incoming

def nonCreditor (t : Terms) (p : Person) : Bool := debtorRole t p || p == t.surety



def persons (t : Terms) : Fact → Option Issue
  | .noticeSent _ p =>
      if p = t.creditor ∨ p = t.surety then none else some (.wrongPerson .recipient p)
  | .security p _ _ =>
      if p = t.original then none else some (.wrongPerson .secured p)
  | .coverageConsent _ _ p =>
      if debtorRole t p then none else some (.wrongPerson .covered p)
  | .demand p _ =>
      if nonCreditor t p then none else some (.wrongPerson .addressee p)
  | .paid p q w _ =>
      if !nonCreditor t p then some (.wrongPerson .payer p)
      else if !(nonCreditor t q || q == t.creditor) then some (.wrongPerson .payee q)
      else if !debtorRole t w then some (.wrongPerson .forWhom w)
      else if p = q then some (.selfPayment p)
      else none
  | .offsetApplied p _ =>
      if debtorRole t p then none else some (.wrongPerson .against p)
  | .opened | .agreed .. | .creditorConsent | .noticeReceived .. | .releaseDeclined ..
  | .coverageDeadline .. | .demandReceived .. | .replyDeadline .. | .replySent ..
  | .replyReceived .. | .remedies .. => none



def prerequisites (t : Terms) (past : List Event) (e : Event) : Option Issue :=
  match e.fact with
  | .noticeSent _ p =>
      if p = t.surety then
        if past.any (fun x => matchesTarget t .security x.fact) then none
        else some .noPriorSecurity
      else none
  | .replySent d _ =>
      if past.any (fun x => decide (x.fact = .demandReceived d)) then none
      else some (.noPriorDemandReceipt d)
  | .coverageDeadline _ _ last | .replyDeadline _ last =>
      if e.day ≤ last then none else some (.lastBeforeEvent last)
  | _ => none

def first {α : Type} (f : α → Option Issue) : List α → Option Issue
  | [] => none
  | a :: xs => match f a with
    | some err => some err
    | none => first f xs

def checkId (e p : Event) : Option Issue :=
  if p.id = e.id then
    if p = e then some .duplicateDelivery else some (.idConflict p)
  else none

def checkTime (e p : Event) : Option Issue :=
  if before p e then none
  else if p.day = e.day ∧ p.order = e.order then some (.tiedTime p.id)
  else some (.outOfOrder p.id)

def checkSlot (e p : Event) : Option Issue :=
  match slot e.fact with
  | none => none
  | some s => if slot p.fact = some s then some (.repeated s p.id) else none

def opening (past : List Event) (e : Event) : Option Issue :=
  match past with
  | [] => if e.fact = .opened then none else some .expectedOpening
  | _ :: _ => if e.fact = .opened then some .repeatedOpening else none

def checkLink (t : Terms) (past : List Event) (e : Event) (r : Link) : Option Issue :=
  if e.id = r.id then some (.selfReference r)
  else if past.any (fun p => p.id == r.id && matchesTarget t r.target p.fact) then none
  else some (match past.find? (fun p => p.id == r.id) with
    | some p => .wrongTarget r p.fact
    | none => .missing r)

def row (t : Terms) (past : List Event) (e : Event) : Option Issue :=
  if e.debt = t.debt then
    first (checkId e) past <|> opening past e <|> first (checkTime e) past <|>
      persons t e.fact <|> first (checkLink t past e) (links e.fact) <|>
      prerequisites t past e <|> first (checkSlot e) past
  else some (.foreignDebt t.debt e.debt)


def explain (tail : List Event) : Issue → Issue
  | .missing r => if tail.any (fun x => x.id == r.id) then .forward r else .missing r
  | other => other

def scan (t : Terms) (past : List Event) : List Event → Option Error
  | [] => none
  | e :: es => match row t past e with
    | some issue => some (.atEvent past.length e (explain es issue))
    | none => scan t (past ++ [e]) es

def project (h : History) : History := { h with events := visible h }



def prepare (h : History) : Except Error History :=
  match roles h.terms with
  | some err => .error err
  | none =>
    if h.events = [] then .error (.emptyBranch h.terms.debt)
    else match scan h.terms [] h.events with
    | some err => .error err
    | none =>
      if visible h = [] then .error (.notOpenBy h.terms.debt h.asOf)
      else .ok (project h)




def Distinct (t : Terms) : Prop :=
  t.creditor ≠ t.original ∧ t.creditor ≠ t.incoming ∧ t.creditor ≠ t.surety ∧
  t.original ≠ t.incoming ∧ t.original ≠ t.surety ∧ t.incoming ≠ t.surety

def Named (t : Terms) : Fact → Prop
  | .noticeSent _ p => p = t.creditor ∨ p = t.surety
  | .security p _ _ => p = t.original
  | .coverageConsent _ _ p => debtorRole t p = true
  | .demand p _ => nonCreditor t p = true
  | .paid p q w _ =>
      nonCreditor t p = true ∧ (nonCreditor t q = true ∨ q = t.creditor) ∧
      debtorRole t w = true ∧ p ≠ q
  | .offsetApplied p _ => debtorRole t p = true
  | _ => True

def Supported (t : Terms) (past : List Event) (e : Event) : Prop :=
  match e.fact with
  | .noticeSent _ p => p = t.surety →
      ∃ x ∈ past, matchesTarget t .security x.fact = true
  | .replySent d _ => ∃ x ∈ past, x.fact = .demandReceived d
  | .coverageDeadline _ _ last | .replyDeadline _ last => e.day ≤ last
  | _ => True

structure GoodAt (t : Terms) (past : List Event) (e : Event) : Prop where
  own : e.debt = t.debt
  fresh : ∀ p ∈ past, p.id ≠ e.id
  start : e.fact = .opened ↔ past = []
  ordered : ∀ p ∈ past, before p e = true
  named : Named t e.fact
  targets : ∀ r ∈ links e.fact, e.id ≠ r.id ∧
    ∃ p ∈ past, p.id = r.id ∧ matchesTarget t r.target p.fact = true
  supported : Supported t past e
  single : ∀ p ∈ past, ∀ s, slot e.fact = some s → slot p.fact ≠ some s

structure Valid (t : Terms) (xs : List Event) : Prop where
  distinct : Distinct t
  nonempty : xs ≠ []
  atRow : ∀ front e rest, xs = front ++ e :: rest → GoodAt t front e

structure Canonical (c : History) : Prop where
  valid : Valid c.terms c.events
  horizon : ∀ e ∈ c.events, e.day ≤ c.asOf

private theorem reject_iff {α : Type} (P : Prop) [Decidable P] (x : α) (alt : Option α) :
    (if P then some x else alt) = none ↔ ¬P ∧ alt = none := by
  by_cases h : P <;> simp [h]

private theorem alt_iff (x y : Option Issue) :
    (x <|> y) = none ↔ x = none ∧ y = none := by
  cases x <;> simp

private theorem first_iff {α : Type} (f : α → Option Issue) (xs : List α) :
    first f xs = none ↔ ∀ a ∈ xs, f a = none := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    cases h : f x <;> simp [first, h, ih]

theorem roles_iff (t : Terms) : roles t = none ↔ Distinct t := by
  simp [roles, Distinct, reject_iff]

theorem persons_iff (t : Terms) (f : Fact) : persons t f = none ↔ Named t f := by
  cases f <;> simp [persons, Named, reject_iff]
  case noticeSent a p => by_cases hp : p = t.creditor <;> simp [hp]
  case paid p q w n => cases nonCreditor t q <;> simp

theorem prerequisites_iff (t : Terms) (past : List Event) (e : Event) :
    prerequisites t past e = none ↔ Supported t past e := by
  unfold prerequisites Supported
  cases e.fact <;> simp

private theorem id_iff (e p : Event) : checkId e p = none ↔ p.id ≠ e.id := by
  by_cases h : p.id = e.id
  · by_cases same : p = e <;> simp [checkId, h, same]
  · simp [checkId, h]

private theorem time_iff (e p : Event) : checkTime e p = none ↔ before p e = true := by
  by_cases h : before p e = true
  · simp [checkTime, h]
  · unfold checkTime
    rw [if_neg h]
    split <;> simp [h]

private theorem slot_iff (e p : Event) :
    checkSlot e p = none ↔ ∀ s, slot e.fact = some s → slot p.fact ≠ some s := by
  unfold checkSlot
  cases slot e.fact <;> simp

private theorem opening_iff (past : List Event) (e : Event) :
    opening past e = none ↔ (e.fact = .opened ↔ past = []) := by
  cases past <;> simp [opening]

theorem link_iff (t : Terms) (past : List Event) (e : Event) (r : Link) :
    checkLink t past e r = none ↔ e.id ≠ r.id ∧
    ∃ p ∈ past, p.id = r.id ∧ matchesTarget t r.target p.fact = true := by
  simp [checkLink, reject_iff]

theorem row_iff (t : Terms) (past : List Event) (e : Event) :
    row t past e = none ↔ GoodAt t past e := by
  unfold row
  by_cases h : e.debt = t.debt
  · rw [if_pos h]
    simp only [alt_iff, and_assoc, first_iff, id_iff, opening_iff, time_iff,
      persons_iff, link_iff, prerequisites_iff, slot_iff]
    constructor
    · rintro ⟨a, b, c, d, f, g, i⟩
      exact ⟨h, a, b, c, d, f, g, i⟩
    · intro v
      exact ⟨v.fresh, v.start, v.ordered, v.named, v.targets, v.supported, v.single⟩
  · rw [if_neg h]
    exact ⟨(fun bad => nomatch bad), fun v => False.elim (h v.own)⟩

theorem scan_iff (t : Terms) (past es : List Event) :
    scan t past es = none ↔
      ∀ front e rest, es = front ++ e :: rest → GoodAt t (past ++ front) e := by
  induction es generalizing past with
  | nil =>
    constructor
    · intro _ front e rest eq
      cases front <;> cases eq
    · intro _; rfl
  | cons x xs ih =>
    have step : scan t past (x :: xs) = none ↔
        row t past x = none ∧ scan t (past ++ [x]) xs = none := by
      cases h : row t past x <;> simp [scan, h]
    rw [step, row_iff, ih]
    constructor
    · rintro ⟨hx, hxs⟩ front e rest eq
      cases front with
      | nil =>
        cases eq
        simpa using hx
      | cons y ys =>
        obtain ⟨rfl, eq'⟩ := List.cons.inj eq
        simpa [List.append_assoc] using hxs ys e rest eq'
    · intro h
      constructor
      · simpa using h [] x xs rfl
      · intro front e rest eq
        simpa [List.append_assoc] using h (x :: front) e rest (by rw [eq]; rfl)

theorem prepare_iff (h c : History) :
    prepare h = .ok c ↔ Valid h.terms h.events ∧ visible h ≠ [] ∧ project h = c := by
  have spec : Valid h.terms h.events ↔
      roles h.terms = none ∧ h.events ≠ [] ∧ scan h.terms [] h.events = none := by
    simp only [roles_iff, scan_iff, List.nil_append]
    constructor
    · intro v
      exact ⟨v.distinct, v.nonempty, v.atRow⟩
    · rintro ⟨a, b, d⟩
      exact ⟨a, b, d⟩
  rw [spec]
  cases hr : roles h.terms with
  | some err => simp [prepare, hr]
  | none =>
    by_cases em : h.events = []
    · simp [prepare, hr, em]
    · cases hs : scan h.terms [] h.events with
      | some err => simp [prepare, hr, em, hs]
      | none =>
        by_cases hv : visible h = [] <;> simp [prepare, hr, em, hs, hv]

theorem mem_project (h : History) (e : Event) :
    e ∈ (project h).events ↔ e ∈ h.events ∧ e.debt = h.terms.debt ∧ e.day ≤ h.asOf := by
  simp [project, visible, List.mem_filter]

theorem before_le {x y : Event} (lt : before x y = true) : x.day ≤ y.day := by
  simp [before] at lt
  rcases lt with h | ⟨h, _⟩
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq h

private theorem split_mem {e : Event} {xs : List Event} (h : e ∈ xs) :
    ∃ front rest, xs = front ++ e :: rest := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨[], xs, rfl⟩
    · obtain ⟨front, rest, eq⟩ := ih ht
      exact ⟨x :: front, rest, by rw [eq]; rfl⟩

private theorem mem_parts {e : Event} {xs ys : List Event} (h : e ∈ xs ++ ys) :
    e ∈ xs ∨ e ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact Or.inl (.head ..)
    · exact (ih ht).imp (List.mem_cons_of_mem x) id

variable {t : Terms} {xs : List Event} {h c : History}

theorem Valid.debt (v : Valid t xs) {e : Event} (he : e ∈ xs) :
    e.debt = t.debt := by
  obtain ⟨front, rest, eq⟩ := split_mem he
  exact (v.atRow front e rest eq).own

theorem Valid.opened (v : Valid t xs) :
    ∃ x rest, xs = x :: rest ∧ x.fact = .opened ∧ ∀ y ∈ rest, y.fact ≠ .opened := by
  cases xs with
  | nil => exact False.elim (v.nonempty rfl)
  | cons x rest =>
    refine ⟨x, rest, rfl, (v.atRow [] x rest rfl).start.mpr rfl, ?_⟩
    intro y hy openedAgain
    obtain ⟨l, r, eq⟩ := split_mem hy
    have g := v.atRow (x :: l) y r (by rw [eq]; rfl)
    cases g.start.mp openedAgain

theorem Valid.unique (v : Valid t xs) {x y : Event}
    (hx : x ∈ xs) (hy : y ∈ xs) (eqId : x.id = y.id) : x = y := by
  obtain ⟨front, rest, eq⟩ := split_mem hx
  rw [eq] at hy
  rcases mem_parts hy with ha | hb
  · exact False.elim ((v.atRow front x rest eq).fresh y ha eqId.symm)
  · rcases List.mem_cons.mp hb with rfl | ht
    · rfl
    · obtain ⟨l, r, eq'⟩ := split_mem ht
      have g := v.atRow (front ++ x :: l) y r (by rw [eq, eq', List.append_assoc]; rfl)
      exact False.elim (g.fresh x (List.mem_append_of_mem_right front (.head ..)) eqId)


theorem Valid.causal (v : Valid t xs) (front : List Event) (e : Event) (rest : List Event)
    (eq : xs = front ++ e :: rest) (r : Link) (hr : r ∈ links e.fact) :
    ∃ p ∈ front, p.id = r.id ∧ p.id ≠ e.id ∧ p.debt = e.debt ∧ before p e = true ∧
      matchesTarget t r.target p.fact = true ∧ ∀ q ∈ xs, q.id = r.id → q = p := by
  have g := v.atRow front e rest eq
  obtain ⟨_, p, hp, hi, ht⟩ := g.targets r hr
  have member : p ∈ xs := by rw [eq]; exact List.mem_append_of_mem_left _ hp
  refine ⟨p, hp, hi, g.fresh p hp, (v.debt member).trans g.own.symm,
    g.ordered p hp, ht, ?_⟩
  intro q hq hId
  exact v.unique hq member (hId.trans hi.symm)

theorem Valid.initial (v : Valid t xs) {ys tail : List Event}
    (eq : xs = ys ++ tail) (ne : ys ≠ []) : Valid t ys := by
  refine ⟨v.distinct, ne, ?_⟩
  intro front e rest pos
  exact v.atRow front e (rest ++ tail) (by rw [eq, pos, List.append_assoc]; rfl)

private theorem initial_filter (v : Valid t xs) (d : Day)
    (l ys : List Event) (eq : xs = l ++ ys) :
    ∃ suffix, ys = ys.filter (fun a => a.debt == t.debt && a.day ≤ d) ++ suffix := by
  induction ys generalizing l with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    have ga := v.atRow l a as eq
    by_cases had : a.day ≤ d
    · obtain ⟨s, hs⟩ := ih (l ++ [a]) (by rw [eq, List.append_assoc]; rfl)
      refine ⟨s, ?_⟩
      rw [List.filter_cons_of_pos _ (by simp [ga.own, had]), List.cons_append, ← hs]
    · have empty : as.filter (fun x => x.debt == t.debt && x.day ≤ d) = [] := by
        apply List.filter_eq_nil.mpr
        intro b hb keep
        obtain ⟨m, n, pos⟩ := split_mem hb
        have gb := v.atRow (l ++ a :: m) b n (by rw [eq, pos, List.append_assoc]; rfl)
        have le := before_le (gb.ordered a (List.mem_append_of_mem_right l (.head ..)))
        simp at keep
        exact had (Nat.le_trans le keep.2)
      refine ⟨a :: as, ?_⟩
      rw [List.filter_cons_of_neg _ (by simp [had]), empty]
      rfl

theorem project_prefix (v : Valid h.terms h.events) :
    ∃ suffix, h.events = (project h).events ++ suffix :=
  initial_filter v h.asOf [] h.events rfl

theorem prepared (ok : prepare h = .ok c) : Canonical c := by
  obtain ⟨v, ne, rfl⟩ := (prepare_iff h c).mp ok
  obtain ⟨tail, eq⟩ := project_prefix v
  exact ⟨v.initial eq ne, fun x hx => ((mem_project h x).mp hx).2.2⟩



theorem prepared_mem (ok : prepare h = .ok c) (e : Event) :
    e ∈ c.events ↔ e ∈ h.events ∧ e.debt = h.terms.debt ∧ e.day ≤ h.asOf := by
  rw [← ((prepare_iff h c).mp ok).2.2]
  exact mem_project h e

private theorem filter_whole (f : Event → Bool) (es : List Event)
    (keep : ∀ x ∈ es, f x = true) : es.filter f = es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons_of_pos _ (keep x (.head ..))]
    exact congrArg (x :: ·) (ih (fun y hy => keep y (.tail x hy)))

theorem Canonical.fixed (v : Canonical c) : prepare c = .ok c := by
  have eq : visible c = c.events := by
    apply filter_whole
    intro x hx
    simp [v.valid.debt hx, v.horizon x hx]
  exact (prepare_iff c c).mpr ⟨v.valid, eq.symm ▸ v.valid.nonempty, by simp [project, eq]⟩

theorem fixed_iff (c : History) : prepare c = .ok c ↔ Canonical c :=
  ⟨prepared, Canonical.fixed⟩



def Hidden (h : History) (x : Event) : Prop :=
  x.debt ≠ h.terms.debt ∨ h.asOf < x.day

private theorem filter_join (f : Event → Bool) (l r : List Event) :
    (l ++ r).filter f = l.filter f ++ r.filter f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hfx : f x <;> simp [List.filter_cons, hfx, ih]



theorem project_insert (h : History) (l noise r : List Event)
    (hide : ∀ x ∈ noise, Hidden h x) :
    project {h with events := l ++ noise ++ r} = project {h with events := l ++ r} := by
  have empty : noise.filter (fun x => x.debt == h.terms.debt && x.day ≤ h.asOf) = [] := by
    apply List.filter_eq_nil.mpr
    intro x hx keep
    simp at keep
    exact (hide x hx).elim (fun hn => hn keep.1) (fun lt => Nat.not_le.mpr lt keep.2)
  simp only [project, visible, filter_join, empty, List.append_nil]

theorem project_append (h : History) (noise : List Event)
    (hide : ∀ x ∈ noise, Hidden h x) :
    project {h with events := h.events ++ noise} = project h := by
  simpa using project_insert h h.events noise [] hide

theorem reject_foreign {e : Event} (mem : e ∈ h.events) (other : e.debt ≠ h.terms.debt) :
    ∃ err, prepare h = .error err := by
  cases eq : prepare h with
  | error err => exact ⟨err, rfl⟩
  | ok out => exact False.elim (other (((prepare_iff h out).mp eq).1.debt mem))



theorem same_result {g : History} (ok : prepare h = .ok c)
    (vg : Valid g.terms g.events) (eq : project g = project h) :
    prepare g = .ok c := by
  obtain ⟨_, ne, hc⟩ := (prepare_iff h c).mp ok
  refine (prepare_iff g c).mpr ⟨vg, ?_, eq.trans hc⟩
  change (project g).events ≠ []
  rw [eq]
  exact ne

theorem future_extension (ok : prepare h = .ok c) (extra : List Event)
    (future : ∀ x ∈ extra, h.asOf < x.day) (valid : Valid h.terms (h.events ++ extra)) :
    prepare {h with events := h.events ++ extra} = .ok c :=
  same_result ok valid (project_append h extra (fun x hx => Or.inr (future x hx)))

private theorem filter_twice (f g : Event → Bool) (sub : ∀ x, g x = true → f x = true)
    (es : List Event) : (es.filter f).filter g = es.filter g := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    by_cases hg : g x = true
    · simp [List.filter_cons, sub x hg, hg, ih]
    · cases hf : f x <;> simp [List.filter_cons, hg, hf, ih]

theorem project_earlier (h : History) (d : Day) (le : d ≤ h.asOf) :
    project {(project h) with asOf := d} = project {h with asOf := d} := by
  have sub : ∀ x : Event, (x.debt == h.terms.debt && x.day ≤ d) = true →
      (x.debt == h.terms.debt && x.day ≤ h.asOf) = true := by
    intro x hx
    simp at hx ⊢
    exact ⟨hx.1, Nat.le_trans hx.2 le⟩
  simp only [project, visible, filter_twice _ _ sub]

private theorem on_valid (v : Valid h.terms h.events) :
    prepare h = (if (project h).events = [] then .error (.notOpenBy h.terms.debt h.asOf)
                 else .ok (project h)) := by
  have hr := (roles_iff _).mpr v.distinct
  have hs : scan h.terms [] h.events = none := (scan_iff _ _ _).mpr v.atRow
  simp [prepare, hr, hs, v.nonempty, project]


theorem prepare_earlier (ok : prepare h = .ok c) (d : Day) (le : d ≤ h.asOf) :
    prepare {c with asOf := d} = prepare {h with asOf := d} := by
  have vc := (prepared ok).valid
  obtain ⟨vh, _, e⟩ := (prepare_iff h c).mp ok
  rw [on_valid (h := {c with asOf := d}) vc, on_valid (h := {h with asOf := d}) vh,
      ← e, project_earlier h d le]
  rfl


theorem Valid.resolve (v : Valid t xs) {e : Event} (he : e ∈ xs) {r : Link}
    (hr : r ∈ links e.fact) :
    ∃ p ∈ xs, p.id = r.id ∧ before p e = true ∧ matchesTarget t r.target p.fact = true := by
  obtain ⟨front, rest, eq⟩ := split_mem he
  obtain ⟨p, hp, hi, _, _, hb, ht, _⟩ := v.causal front e rest eq r hr
  exact ⟨p, by rw [eq]; exact List.mem_append_of_mem_left _ hp, hi, hb, ht⟩

theorem Valid.single (v : Valid t xs) {x y : Event} {s : Slot}
    (hx : x ∈ xs) (hy : y ∈ xs) (sx : slot x.fact = some s) (sy : slot y.fact = some s) :
    x = y := by
  obtain ⟨front, rest, eq⟩ := split_mem hx
  rw [eq] at hy
  rcases mem_parts hy with ha | hb
  · exact False.elim ((v.atRow front x rest eq).single y ha s sx sy)
  · rcases List.mem_cons.mp hb with rfl | ht
    · rfl
    · obtain ⟨l, r, eq'⟩ := split_mem ht
      have g := v.atRow (front ++ x :: l) y r (by rw [eq, eq', List.append_assoc]; rfl)
      exact False.elim (g.single x (List.mem_append_of_mem_right front (.head ..)) s sy sx)



theorem Valid.reply_chain (v : Valid t xs) {e : Event} {dispatch : EventId}
    (he : e ∈ xs) (fact : e.fact = .replyReceived dispatch) :
    ∃ d receipt sent : Event, ∃ p n denied,
      d ∈ xs ∧ receipt ∈ xs ∧ sent ∈ xs ∧ d.fact = .demand p n ∧
      receipt.fact = .demandReceived d.id ∧ sent.fact = .replySent d.id denied ∧
      sent.id = dispatch ∧ before d receipt = true ∧
      before receipt sent = true ∧ before sent e = true := by
  obtain ⟨sent, hs, hi, hb, ht⟩ :=
    v.resolve he (r := ⟨dispatch, .reply⟩) (by simp [fact, links])
  cases fs : sent.fact <;> simp [fs, matchesTarget] at ht
  case replySent dId denied =>
    obtain ⟨l, r, eq⟩ := split_mem hs
    have g := v.atRow l sent r eq
    have supp := g.supported
    unfold Supported at supp
    rw [fs] at supp
    obtain ⟨receipt, hr, fr⟩ := supp
    have mem : receipt ∈ xs := by rw [eq]; exact List.mem_append_of_mem_left _ hr
    obtain ⟨d, hd, hid, prior, typ⟩ :=
      v.resolve mem (r := ⟨dId, .demand⟩) (by simp [fr, links])
    change d.id = dId at hid
    cases fd : d.fact <;> simp [fd, matchesTarget] at typ
    case demand p n =>
      exact ⟨d, receipt, sent, p, n, denied, hd, mem, hs, fd,
        by rw [fr, hid], by rw [fs, hid], hi, prior, g.ordered receipt hr, hb⟩



theorem Valid.coverage_chain (v : Valid t xs) {e : Event} {s n : EventId} {last : Day}
    (he : e ∈ xs) (fact : e.fact = .coverageDeadline s n last) :
    ∃ sec agr notice : Event, ∃ limit sub route clause offered,
      sec ∈ xs ∧ agr ∈ xs ∧ notice ∈ xs ∧ sec.id = s ∧ notice.id = n ∧
      sec.fact = .security t.original limit sub ∧ agr.fact = .agreed route clause offered ∧
      notice.fact = .noticeSent agr.id t.surety ∧ before sec notice = true ∧
      before agr notice = true ∧ before notice e = true ∧ e.day ≤ last := by
  obtain ⟨sec, hs, his, _, ts⟩ :=
    v.resolve he (r := ⟨s, .security⟩) (by simp [fact, links])
  obtain ⟨notice, hn, hin, nb, tn⟩ :=
    v.resolve he (r := ⟨n, .noticeToSurety⟩) (by simp [fact, links])
  obtain ⟨a, b, pos⟩ := split_mem he
  have lim := (v.atRow a e b pos).supported
  unfold Supported at lim
  rw [fact] at lim
  cases fn : notice.fact <;> simp [fn, matchesTarget] at tn
  case noticeSent id p =>
    subst p
    obtain ⟨agr, ha, hia, ab, ta⟩ :=
      v.resolve hn (r := ⟨id, .agreement⟩) (by simp [fn, links])
    change agr.id = id at hia
    obtain ⟨l, r, eq⟩ := split_mem hn
    have g := v.atRow l notice r eq
    have supp := g.supported
    unfold Supported at supp
    rw [fn] at supp
    obtain ⟨prior, hp, tc⟩ := supp rfl
    have mem : prior ∈ xs := by rw [eq]; exact List.mem_append_of_mem_left _ hp
    have sl : ∀ x : Event, matchesTarget t .security x.fact = true →
        slot x.fact = some .security := by
      intro x
      cases x.fact <;> simp [matchesTarget, slot]
    have same := v.single hs mem (sl sec ts) (sl prior tc)
    subst prior
    cases fs : sec.fact <;> simp [fs, matchesTarget] at ts
    case security whom limit sub =>
      subst whom
      cases fa : agr.fact <;> simp [fa, matchesTarget] at ta
      case agreed route clause offered =>
        exact ⟨sec, agr, notice, limit, sub, route, clause, offered, hs, ha, hn,
          his, hin, fs, fa, by rw [fn, hia], g.ordered sec hp, ab, nb, lim⟩


private theorem scan_failure {past es : List Event} {i : Nat} {e : Event} {why : Issue}
    (bad : scan t past es = some (.atEvent i e why)) :
    ∃ front rest problem, es = front ++ e :: rest ∧ i = (past ++ front).length ∧
      scan t past front = none ∧ row t (past ++ front) e = some problem ∧
      why = explain rest problem := by
  induction es generalizing past with
  | nil => cases bad
  | cons x xs ih =>
    cases step : row t past x with
    | some issue =>
      simp [scan, step] at bad
      obtain ⟨rfl, rfl, rfl⟩ := bad
      exact ⟨[], xs, issue, rfl, by simp, rfl, by simpa using step, rfl⟩
    | none =>
      have next : scan t (past ++ [x]) xs = some (.atEvent i e why) := by
        simpa [scan, step] using bad
      obtain ⟨l, r, problem, pos, idx, prev, fail, reason⟩ := ih next
      exact ⟨x :: l, r, problem, by rw [pos]; rfl, by simpa using idx,
        by simp [scan, step, prev], by simpa using fail, reason⟩

theorem error_address {i : Nat} {e : Event} {why : Issue}
    (bad : prepare h = .error (.atEvent i e why)) :
    ∃ front rest problem, h.events = front ++ e :: rest ∧ i = front.length ∧
      (∀ l p r, front = l ++ p :: r → GoodAt h.terms l p) ∧
      ¬GoodAt h.terms front e ∧ row h.terms front e = some problem ∧
      why = explain rest problem := by
  have hs : scan h.terms [] h.events = some (.atEvent i e why) := by
    unfold prepare at bad
    cases hr : roles h.terms with
    | some err =>
      have he : err = .atEvent i e why := by simpa [hr] using bad
      rw [he] at hr
      unfold roles at hr
      repeat' first | split at hr | cases hr
    | none =>
      rw [hr] at bad
      by_cases em : h.events = []
      · simp [em] at bad
      · cases eq : scan h.terms [] h.events with
        | none => by_cases eqv : visible h = [] <;> simp [em, eq, eqv] at bad
        | some err =>
          have he : err = .atEvent i e why := by simpa [em, eq] using bad
          rw [he]
  obtain ⟨front, rest, problem, pos, idx, prev, fail, reason⟩ := scan_failure hs
  refine ⟨front, rest, problem, pos, idx, (scan_iff _ _ _).mp prev, ?_, fail, reason⟩
  intro good
  have ok := (row_iff _ _ _).mpr good
  rw [List.nil_append, ok] at fail
  contradiction

end Life.Timeline
