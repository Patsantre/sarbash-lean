import Dogma.EstateResidualPaid
import Dogma.PromiseReceipts
import Dogma.PersonalDeath




set_option autoImplicit false
namespace Dogma.Personal.Transfer.Heirs.History
open Promise

structure Line where
  source : Personal.File
  terms : Replacement.Attributes

structure Input where
  cover : Cover
  main : Line
  second : Option Line
  currency : Key
  notice : Promise.Death.Notice
  start : Moment
  cut : Moment
  direct : List (Item Delivery)

  book : List (Key × Item Delivery)

  entries : List Cession.Receipt

  ordinary : Evidence

structure Plea where
  raisedBy : Person
  against : Person
  instrument : Key
  principal : Key
  estate : Key
  deriving DecidableEq, Repr

def target (h : Input) : Plea :=
  ⟨h.cover.guaranty.surety,h.cover.guaranty.creditor,h.cover.guaranty.id,
   h.main.source.debt.key,h.notice.event.estate⟩



def barred (h : Input) (r : Plea) :=
  h.notice.proof.deceased == .yes &&
  h.notice.event.happened.through h.notice.learned && h.notice.learned.through h.cut &&
  h.main.source.debt.debtor == h.notice.event.who &&
  h.cover.guaranty.id != h.main.source.debt.key &&
  Promise.Death.listed h.cover h.main.source h.notice && r == target h

def Linked (h : Input) :=
  let b := h.main.source.debt
  let c := h.cover
  let d := h.notice.event.happened
  h.notice.proof.deceased = .yes ∧ d.through h.notice.learned = true ∧
  h.notice.learned.through h.cut = true ∧ b.debtor = h.notice.event.who ∧
  c.guaranty.id ≠ b.key ∧ c.signed.earlier d = true ∧ h.main.source.born.earlier d = true ∧
  c.guaranty.effectiveFrom ≤ d.day ∧ c.guaranty.activeOn d.day = true ∧
  Founded c.guaranty ∧
  included c.guaranty c.words c.catalogue c.agreements c.signed h.main.source = true ∧
  b.debtor = c.guaranty.debtor ∧ b.creditor = c.guaranty.creditor ∧
  (c.guaranty.scope = .specified b.key ∨ c.guaranty.scope = .allExistingAndFuture)

theorem barred_iff (h r) : barred h r = true ↔ Linked h ∧ r = target h := by
  simp only [barred,Linked,Promise.Death.listed,threshold,Bool.and_eq_true,beq_iff_eq,
    bne_iff_ne,decide_eq_true_eq,and_assoc]

def earlier (h : Input) := Residual.prior h.cut h.direct
def fromDebtor (h : Input) := volume h.main.source.debt h.cut (earlier h)

structure Amounts where
  here : Nat
  other : Nat
  deriving Repr, DecidableEq

def Amounts.used (u : Amounts) := u.here + u.other
def Amounts.add (u : Amounts) (k : Key) (j : Cession.Receipt) : Amounts :=
  if j.delivery.what.forKey = k then {u with here := u.here + j.attributed}
  else {u with other := u.other + j.attributed}

def tally (k : Key) (js : List Cession.Receipt) :=
  js.foldl (fun u j => Amounts.add u k j) ⟨0,0⟩
def prior (h : Input) := tally h.main.source.debt.key h.entries

theorem totalBooked (k : Key) (js : List Cession.Receipt) :
    (tally k js).used = Portfolio.total (js.map Cession.Receipt.attributed) := by
  have aux (u : Amounts) (xs : List Cession.Receipt) :
      (xs.foldl (fun v j => Amounts.add v k j) u).used =
      u.used + Portfolio.total (xs.map Cession.Receipt.attributed) := by
    induction xs generalizing u with
    | nil => simp [Portfolio.total]
    | cons j js ih =>
      rw [List.foldl_cons,ih]
      simp only [Amounts.add,Amounts.used,List.map,Portfolio.total]
      split <;> simp only <;> omega
  simpa [tally,Amounts.used] using aux ⟨0,0⟩ js


def original (j : Cession.Receipt) := (j.delivery.what.forKey, Single.original j)
def cash (h : Input) := h.book.map Prod.snd

def portfolioScope (c : Cover) :=
  match c.guaranty.scope with
  | .allExistingAndFuture => true
  | _ => false

theorem portfolioScope_iff (c) :
    portfolioScope c = true ↔ c.guaranty.scope = .allExistingAndFuture := by
  cases e : c.guaranty.scope <;> simp [portfolioScope,e]

def select (h : Input) (k : Key) : Option Line :=
  if k = h.main.source.debt.key then some h.main else do
    let b ← h.second
    guard (b.source.debt.key == k && portfolioScope h.cover &&
      decide (b.source.debt ∈ h.cover.catalogue) &&
      decide (h.main.source.debt ∈ h.cover.catalogue) &&
      EventKeys.distinct (h.cover.catalogue.map Bond.key))
    return b

theorem select_iff (h k b) : select h k = some b ↔
    (k = h.main.source.debt.key ∧ b = h.main) ∨
    (k ≠ h.main.source.debt.key ∧ h.second = some b ∧ b.source.debt.key = k ∧
     h.cover.guaranty.scope = .allExistingAndFuture ∧ b.source.debt ∈ h.cover.catalogue ∧
     h.main.source.debt ∈ h.cover.catalogue ∧
     EventKeys.Unique (h.cover.catalogue.map Bond.key)) := by
  by_cases m : k = h.main.source.debt.key
  · simp [select,m,eq_comm]
  cases a : h.second with
  | none => simp [select,m,a]
  | some line =>
    by_cases p : line = b
    · subst line
      simp [select,m,a,guard,portfolioScope_iff,EventKeys.distinct_iff,and_assoc]
    simp [select,m,a,guard,p]

def adjusted (h : Input) (u : Amounts) := {h.cover with spent := u.used}

def balanceAt (h : Input) (b : Line) (u : Amounts) :=
  Promise.Receipts.remaining b.source h.currency
    (if b.source.debt.key = h.main.source.debt.key then fromDebtor h + u.here else u.other)

def before (h : Input) := Promise.Receipts.remaining h.main.source h.currency (fromDebtor h)
def net (h : Input) := balanceAt h h.main (prior h)

theorem due (h) : (net h).due = h.main.source.debt.units - (fromDebtor h + (prior h).here) := by
  simp [net,balanceAt,Promise.Receipts.remaining]


def checkOne (h : Input) (u : Amounts) (j : Cession.Receipt) :=
  j.delivery.time.through h.cut &&
  (select h j.delivery.what.forKey).any fun b =>
    (Single.process (adjusted h u) (balanceAt h b u) b.terms h.start
      j.delivery.time (Single.original j)).any fun p =>
        j == Single.record (balanceAt h b u) (Single.original j) p.2.successor.units

def Posting (h : Input) (u : Amounts) (j : Cession.Receipt) :=
  j.delivery.time.through h.cut = true ∧
  ∃ b w z, select h j.delivery.what.forKey = some b ∧
    Single.process (adjusted h u) (balanceAt h b u) b.terms h.start
      j.delivery.time (Single.original j) = some (w,z) ∧
    j = Single.record (balanceAt h b u) (Single.original j) z.successor.units

theorem checkOne_iff (h u j) : checkOne h u j = true ↔ Posting h u j := by
  cases p : select h j.delivery.what.forKey with
  | none => simp [Posting,checkOne,p,Option.any]
  | some b =>
    cases q : Single.process (adjusted h u) (balanceAt h b u) b.terms h.start
      j.delivery.time (Single.original j) with
    | none => simp [Posting,checkOne,p,q,Option.any]
    | some pair =>
      rcases pair with ⟨w,z⟩
      simp [Posting,checkOne,p,q,Option.any]
      intro _
      constructor
      · exact fun a => ⟨w,z,⟨rfl,rfl⟩,a⟩
      rintro ⟨_,_,⟨rfl,rfl⟩,e⟩
      exact e

def replay (h : Input) (u : Amounts) : List Cession.Receipt → Bool
  | [] => true
  | j :: js => checkOne h u j && replay h (u.add h.main.source.debt.key j) js

inductive Chain (h : Input) : Amounts → List Cession.Receipt → Prop
  | nil (u) : Chain h u []
  | step {u j js} (first : Posting h u j)
      (rest : Chain h (u.add h.main.source.debt.key j) js) : Chain h u (j :: js)

theorem replay_iff (h u js) : replay h u js = true ↔ Chain h u js := by
  induction js generalizing u with
  | nil => exact ⟨fun _ => .nil u,fun _ => rfl⟩
  | cons j js ih =>
    rw [replay,Bool.and_eq_true,checkOne_iff,ih]
    exact ⟨fun ⟨a,b⟩ => .step a b,fun p => by cases p; exact ⟨by assumption,by assumption⟩⟩

def books (h : Input) :=
  h.start.through h.cut && h.notice.event.happened.through h.start &&
  h.entries.map original == h.book && Trace.ordered (cash h) &&
  EventKeys.disjoint (earlier h) (cash h) &&
  replay h ⟨0,0⟩ h.entries && h.cover.spent == (prior h).used &&
  decide (fromDebtor h + (prior h).here ≤ h.main.source.debt.units) &&
  h.cover.guaranty.totalPaymentLimit.all (fun l => decide (h.cover.spent ≤ l))

def Books (h : Input) :=
  h.start.through h.cut = true ∧ h.notice.event.happened.through h.start = true ∧
  h.entries.map original = h.book ∧ Trace.Admissible (cash h) ∧
  (∀ p ∈ earlier h, ∀ e ∈ cash h, p.uid ≠ e.uid) ∧ Chain h ⟨0,0⟩ h.entries ∧
  h.cover.spent = (prior h).here + (prior h).other ∧
  fromDebtor h + (prior h).here ≤ h.main.source.debt.units ∧
  ∀ l, h.cover.guaranty.totalPaymentLimit = some l → h.cover.spent ≤ l

theorem books_iff (h) : books h = true ↔ Books h := by
  cases a : h.cover.guaranty.totalPaymentLimit <;>
    simp [books,Books,a,Option.all,Trace.ordered_iff,EventKeys.disjoint_iff,replay_iff,
      Amounts.used,and_assoc]

theorem eachPosting (h j) (ok : Books h) (mem : j ∈ h.entries) :
    original j ∈ h.book ∧ ∃ u, Posting h u j := by
  obtain ⟨_,_,alias,_,_,chain,_⟩ := ok
  refine ⟨by rw [←alias]; exact List.mem_map_of_mem _ mem,?_⟩
  have follows (u xs) (p : Chain h u xs) (m : j ∈ xs) : ∃ v, Posting h v j := by
    induction p with
    | nil => cases m
    | @step v i xs first _ ih =>
      rcases List.mem_cons.mp m with rfl | tail
      · exact ⟨v,first⟩
      exact ih tail
  exact follows _ _ chain mem



theorem previousTitle (h j) (ok : Books h) (mem : j ∈ h.entries) :
    j.basis = h.cover.guaranty.id ∧ j.basis ≠ j.delivery.what.forKey ∧
    j.delivery.what.giver = h.cover.guaranty.surety ∧
    ∃ u b w z, select h j.delivery.what.forKey = some b ∧
      Single.process (adjusted h u) (balanceAt h b u) b.terms h.start
        j.delivery.time (Single.original j) = some (w,z) ∧
      z.successor = {b.source.debt with creditor := h.cover.guaranty.surety, units := j.attributed} ∧
      z.date = j.delivery.time ∧ z.terms = b.terms ∧
      j.attributed + w.excessP = j.delivery.what.units ∧
      Law (Single.fund (adjusted h u) (balanceAt h b u) b.terms (Single.original j) w)
        j.delivery.time := by
  obtain ⟨u,_,b,w,z,sel,run,eq⟩ := (eachPosting _ _ ok mem).2
  have amt := congrArg Cession.Receipt.attributed eq
  have key := congrArg (fun r : Cession.Receipt => r.delivery.what.forKey) eq
  change j.attributed = z.successor.units at amt
  change j.delivery.what.forKey = (balanceAt h b u).principal.key at key
  obtain ⟨id,apart,giver,_,_,sum,_⟩ := Single.credited _ _ _ _ _ _ _ _ run
  obtain ⟨ident,terms,date,_⟩ := Single.identity _ _ _ _ _ _ _ _ run
  have law := ((title ..).mp ((Transfer.together ..).mpr ((Single.trace ..).mp run).2.2)).1
  refine ⟨id,by rw [key]; exact apart,giver,u,b,w,z,sel,run,?_,date,terms,?_,law⟩
  · rw [amt]; exact ident
  rw [amt]; exact sum

theorem sole (h) (ok : Books h)
    (single : h.cover.guaranty.scope ≠ .allExistingAndFuture ∨ h.second = none) :
    (prior h).other = 0 ∧ h.cover.spent = (prior h).here := by
  have matching : ∀ j ∈ h.entries, j.delivery.what.forKey = h.main.source.debt.key := by
    intro j m
    obtain ⟨_,_,b,_,_,sel,_⟩ := (eachPosting _ _ ok m).2
    rcases (select_iff ..).mp sel with a | b
    · exact a.1
    rcases single with scope | missing
    · exact False.elim (scope b.2.2.2.1)
    have bad := b.2.1
    rw [missing] at bad
    cases bad
  have same (xs : List Cession.Receipt) (u : Amounts)
      (p : ∀ j ∈ xs, j.delivery.what.forKey = h.main.source.debt.key) :
      (xs.foldl (fun v j => Amounts.add v h.main.source.debt.key j) u).other = u.other := by
    induction xs generalizing u with
    | nil => rfl
    | cons i xs ih =>
      rw [List.foldl_cons,ih _ (fun j m => p j (List.mem_cons_of_mem _ m))]
      simp [Amounts.add,p i (List.mem_cons_self _ _)]
  have zero : (prior h).other = 0 := same _ ⟨0,0⟩ matching
  obtain ⟨_,_,_,_,_,_,spent,_⟩ := ok
  exact ⟨zero,by rw [spent,zero,Nat.add_zero]⟩

theorem oneDebt (h) (ok : Books h)
    (single : h.cover.guaranty.scope ≠ .allExistingAndFuture) :
    (prior h).other = 0 ∧ h.cover.spent = (prior h).here :=
  sole h ok (.inl single)


theorem projections (h : Input) :
    (prior h).here = Portfolio.total
      ((h.entries.filter (fun j => j.delivery.what.forKey == h.main.source.debt.key)).map
        Cession.Receipt.attributed) ∧
    (prior h).other = Portfolio.total
      ((h.entries.filter (fun j => j.delivery.what.forKey != h.main.source.debt.key)).map
        Cession.Receipt.attributed) := by
  let k := h.main.source.debt.key
  have sums (js : List Cession.Receipt) (u : Amounts) :
      let v := js.foldl (fun q j => Amounts.add q k j) u
      v.here = u.here + Portfolio.total
        ((js.filter (fun j => j.delivery.what.forKey == k)).map Cession.Receipt.attributed) ∧
      v.other = u.other + Portfolio.total
        ((js.filter (fun j => j.delivery.what.forKey != k)).map Cession.Receipt.attributed) := by
    induction js generalizing u with
    | nil => simp [Portfolio.total]
    | cons j js ih =>
      obtain ⟨a,b⟩ := ih (u.add k j)
      simp only [List.foldl_cons,a,b]
      by_cases eq : j.delivery.what.forKey = k
      · simp [Amounts.add,eq,List.filter,Portfolio.total,Nat.add_assoc]
      have ne : (j.delivery.what.forKey == k) = false := by simp [eq]
      have yes : (j.delivery.what.forKey != k) = true := (bne_iff_ne ..).mpr eq
      simp [Amounts.add,ne,yes,eq,List.filter,Portfolio.total,Nat.add_assoc]
  simpa [prior,tally,k] using sums h.entries ⟨0,0⟩


theorem settled (h) (ok : Books h) :
    fromDebtor h + (prior h).here + (net h).due = h.main.source.debt.units ∧
    h.cover.spent = Portfolio.total (h.entries.map Cession.Receipt.attributed) ∧
    (∀ l, h.cover.guaranty.totalPaymentLimit = some l → h.cover.spent ≤ l) := by
  obtain ⟨_,_,_,_,_,_,s,b,lim⟩ := ok
  refine ⟨?_,?_,lim⟩
  · rw [due]; omega
  rw [←totalBooked]; exact s

end Dogma.Personal.Transfer.Heirs.History
