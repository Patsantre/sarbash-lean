import Dogma.DisciplineCompare



set_option autoImplicit false
namespace Dogma.Overdue.Period.Discipline.Comparison

def normalFrom (c : Case) (i : Inquiry) (first : Nat) : Nat → Bool
  | 0 => true
  | n+1 => normalFrom c i first n &&
    decide (PublicationFile.route c.book.reason.debt c.asOf.day (first+n) i.papers.rates.special
      = .normal)

theorem normal_iff (c i first n) : normalFrom c i first n = true ↔
    ∀ d, first ≤ d → d < first+n →
      PublicationFile.route c.book.reason.debt c.asOf.day d i.papers.rates.special = .normal := by
  induction n with
  | zero =>
    constructor
    · intro _ d h g; omega
    · intro _; rfl
  | succ n ih =>
    rw [normalFrom,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨a,b⟩ d lo hi
      by_cases e : d = first+n
      · rw [e]; exact b
      · exact a d lo (by omega)
    · intro q
      exact ⟨fun d lo hi => q d lo (by omega),q _ (by omega) (by omega)⟩

def plain (c : Case) (i : Inquiry) :=
  ready c && normalFrom c i c.start.day (count c)

def Normal (c : Case) (i : Inquiry) :=
  ready c = true ∧ ∀ d, c.start.day ≤ d → d ≤ c.throughDay →
    PublicationFile.route c.book.reason.debt c.asOf.day d i.papers.rates.special = .normal

theorem plain_iff (c i) : plain c i = true ↔ Normal c i := by
  rw [plain,Bool.and_eq_true,normal_iff]
  unfold Normal count
  exact and_congr_right fun _ => ⟨fun a d h k => a d h (by omega),
    fun a d h k => a d h (by omega)⟩

def ids (s : Sample) := (s.rows.bind Entry.deliveries).map Item.uid


def separate (c : Case) (s : Sample) :=
  let b := c.book.reason.debt
  decide ((b.deal,b.key) ∉ names s) &&
    EventKeys.distinct (ids s ++ c.book.payments.map Item.uid)

theorem separate_iff (c s) :
    separate c s = true ↔
      (∀ a ∈ s.rows, (a.debt.deal,a.debt.key) ≠ (c.book.reason.debt.deal,c.book.reason.debt.key)) ∧
      EventKeys.Unique (ids s ++ c.book.payments.map Item.uid) := by
  simp [separate,EventKeys.distinct_iff,names,List.mem_map]

def lending (v) (c : Case) (u) (i : Inquiry) (y w k) :=
  if plain c i && fits c i k && (k == 0 || separate c i.stats) then
    price (principal v c u) (PolicyTest.credit c.book.reason.debt c.asOf i.papers k)
      c.start.day (count c) y w
  else none

theorem lending_iff (v c u i y w k n) : lending v c u i y w k = some n ↔
    Normal c i ∧ fits c i k = true ∧ (k = 0 ∨ separate c i.stats = true) ∧
    amount v c u (PolicyTest.credit c.book.reason.debt c.asOf i.papers k) y w n := by
  simp [lending,Defects.if_result,plain_iff,computed,amount,and_assoc]

theorem not_self {v c u i y w k n} (h : lending v c u i y w k = some n) (p : 0 < k)
    (a : Entry) (j : a ∈ i.stats.rows) :
    a.debt.deal ≠ c.book.reason.debt.deal ∨ a.debt.key ≠ c.book.reason.debt.key := by
  have z := ((lending_iff ..).mp h).2.2.1.resolve_left (Nat.ne_of_gt p)
  have r := ((separate_iff ..).mp z).1 a j
  by_cases e : a.debt.deal = c.book.reason.debt.deal
  · exact Or.inr fun b => r (by rw [b,e])
  · exact Or.inl e

theorem unchanged (v c u i y w k) (no : i.papers.rates.special = none)
    (ok : k = 0 ∨ separate c i.stats = true) :
    lending v c u i y w k = borrowing v c u i y w k := by
  have yes : ∀ n, lending v c u i y w k = some n ↔ borrowing v c u i y w k = some n := by
    intro n
    rw [lending_iff,borrowing_iff]
    simp [Normal,no,ok,PublicationFile.route,and_left_comm,and_assoc]
  cases a : lending v c u i y w k with
  | none =>
    cases b : borrowing v c u i y w k with
    | none => rfl
    | some n => exact a.symm.trans ((yes n).mpr b)
  | some n => exact ((yes n).mp a).symm



structure Market where
  code : Key
  values : List Publication
  approved : Evidence
  deriving Repr, DecidableEq

def available (c : Case) (m : Market) (d : Nat) :=
  (m.values.filter fun p => p.market == m.code &&
    c.book.reason.debt.object == .money p.currency && p.product == .retailDeposit &&
    decide (p.lo ≤ d ∧ d ≤ p.hi ∧ p.known ≤ c.asOf.day ∧ d ≤ c.asOf.day)).map Publication.rate

def Mean (c : Case) (m : Market) (d n : Nat) :=
  ∃ p ∈ m.values, p.market = m.code ∧ c.book.reason.debt.object = .money p.currency ∧
    p.product = .retailDeposit ∧ p.lo ≤ d ∧ d ≤ p.hi ∧ p.known ≤ c.asOf.day ∧
    d ≤ c.asOf.day ∧ p.rate = n

theorem source (c m d n) : n ∈ available c m d ↔ Mean c m d n := by
  simp [available,Mean,List.mem_filter,List.mem_map,and_assoc]

def hypothetical (c : Case) (m : Market) (d : Nat) :=
  if m.approved == .yes then Injury.Replace.unique (available c m d) else none

theorem hypothetical_iff (c m d n) :
    hypothetical c m d = some n ↔ m.approved = .yes ∧ Mean c m d n ∧
      ∀ u, Mean c m d u → u = n := by
  simp [hypothetical,Defects.if_result,Injury.Replace.price_iff,source,and_assoc]

def deposit (v) (c : Case) (u) (i : Inquiry) (m : Market) (y w) :=
  if plain c i then price (principal v c u) (hypothetical c m) c.start.day (count c) y w
  else none

theorem deposit_iff (v c u i m y w n) : deposit v c u i m y w = some n ↔
    Normal c i ∧ amount v c u (hypothetical c m) y w n := by
  simp [deposit,Defects.if_result,plain_iff,computed,amount]

end Dogma.Overdue.Period.Discipline.Comparison
