import EqD
import EqBLedger



set_option autoImplicit false
namespace Mixed.E
open Life Life.Ledger Life.Model

def slice (b : Book) (day : Day) : History := ⟨b.terms, day, b.events⟩
def query (p : Rules) (b : Book) := Model.review (slice b 0) p b

theorem clock (p : Rules) (b : Book) (d : Day) :
    Model.review (slice b d) p b = query p b := by
  funext i q
  unfold query Model.review
  cases b.lookup i <;> rfl

theorem answer {i : Input} {a : Answer} (h : Model.evaluate i = .ok a) :
    a.review = query i.rules a.book := by
  have d := (graph _ _).mp h
  have e : slice a.book a.h.asOf = a.h := by
    rw [slice, fixed_terms d.money, (evaluate_sound d.money).2]
  unfold Answer.review
  rw [d.reading, ← clock _ _ a.h.asOf, e]


def Background (p : Rules) (b : Book) (l : Line) (q : Path) : Prop :=
  let r := debt (prior (slice b 0) l.event) p
  match q with
  | .equalPair | .agreedShare _ => r.mode? = some .solidary
  | .incomingRight .. => r.comparison?.isSome = true ∧ r.original = some true
  | .suretyRight => match l.flow with | .cash .surety .. => True | _ => False
  | .refund => True
  | .agreedSubstitute _ | .repeatRegress => False

theorem background (p : Rules) (b : Book) (l : Line) (q : Path) :
    fits (slice b 0) p l q = true ↔ Background p b l q := by
  cases q <;> simp [fits, Background]
  cases l.flow <;> try simp
  case cash r _ _ => cases r <;> simp

def other (t : Terms) (x : Person) := if x = t.original then t.incoming else t.original



def Amount (t : Terms) (l : Line) (q : Path) (x w d m : Nat) : Prop :=
  let n := l.credited
  match q with
  | .equalPair => debtorRole t x = true ∧ n = t.principal ∧
      n % 2 = 0 ∧ d = other t x ∧ m = n - n/2
  | .agreedShare own => debtorRole t x = true ∧ n = t.principal ∧
      own ≤ n ∧ d = other t x ∧ m = n - own
  | .agreedSubstitute a => debtorRole t x = true ∧ a ≤ n ∧ d = other t x ∧ m = a
  | .incomingRight a fullOnly => x = t.incoming ∧ w = t.original ∧ t.business = true ∧
      (fullOnly = true → n = t.principal) ∧ a ≤ n ∧ d = t.original ∧ m = a
  | .suretyRight => x = t.surety ∧ d = w ∧ m = n
  | .refund => d = t.creditor ∧ m = l.excess
  | .repeatRegress => x = t.surety ∧ l.prior = 0 ∧ d = w ∧ m = l.excess

def value (l : Line) : Pool → Money
  | .credited => l.credited
  | .excess => l.excess

def Expense (t : Terms) (l : Line) (q : Path) (y d m : Nat) : Prop :=
  l.bearer = some y ∧ 0 < value l q.pool ∧
  ∃ x w, attribution l = some (x,w) ∧ (q ≠ .refund → y = x) ∧ Amount t l q x w d m

def Source (p : Rules) (b : Book) (i : EventId) (q : Path) (y d m : Nat) : Prop :=
  ∃ l, b.lookup i = some l ∧ Background p b l q ∧ Expense b.terms l q y d m

def Paid (b : Book) (i : EventId) (q : Path) : Prop :=
  ∃ l ∈ b.entries, ∃ bearer why, l.flow = .reimbursement i q bearer why

def Agrees (b : Book) (i : EventId) (q : Path) : Prop :=
  ∀ old, Paid b i old → old.pool = q.pool → old = q

theorem rowLe (f : Line → Money) {b : Book} {l : Line} (mem : l ∈ b.entries) :
    f l ≤ total f b.entries := by
  obtain ⟨xs,ys,e⟩ := locate_line mem
  rw [e, total_append, total]
  exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem sole {b : Book} {l : Line} (bal : Balanced b.terms.principal b)
    (mem : l ∈ b.entries) :
    (b.remaining == 0 && b.credited == l.credited) = (l.credited == b.terms.principal) := by
  have le : l.credited ≤ b.credited := rowLe _ mem
  have eq := bal.allocation
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, Money] at *
  omega

theorem errIf {α : Type} (P : Prop) [Decidable P] (g : Gap) (a : Except Gap α) (x : α) :
    (if P then .error g else a) = Except.ok x ↔ ¬P ∧ a = .ok x := by
  by_cases h : P <;> simp [h]

theorem errElse {α : Type} (P : Prop) [Decidable P] (g : Gap) (a : Except Gap α) (x : α) :
    (if P then a else .error g) = Except.ok x ↔ P ∧ a = .ok x := by
  by_cases h : P <;> simp [h]

set_option maxHeartbeats 900000 in
theorem expense_iff {b : Book} {l : Line} (bal : Balanced b.terms.principal b)
    (mem : l ∈ b.entries) (q : Path) (y d m : Nat) :
    l.bearer = some y ∧ entitlement b.terms b l q = .ok (d,m) ↔
    Expense b.terms l q y d m := by
  unfold Expense
  by_cases own : l.bearer = some y
  · cases a : attribution l with
    | none =>
      simp [own,entitlement,a,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
    | some xy =>
      obtain ⟨x,w⟩ := xy
      cases q <;>
        simp [a, own, entitlement, sole bal mem, Path.pool, value, Amount, other, equalShares,
          bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
          beq_iff_eq, bne_iff_ne, Nat.pos_iff_ne_zero, and_assoc, errIf, errElse,
          not_and, not_or]
      all_goals try (intros; exact and_congr eq_comm eq_comm)
      by_cases even : l.credited % 2 = 0 <;> simp [even]
      intros; exact and_congr eq_comm eq_comm
  · simp [own]

theorem expense_le {t : Terms} {l : Line} {q : Path} {y d m : Nat}
    (ex : Expense t l q y d m) : m ≤ value l q.pool := by
  obtain ⟨_,_,x,w,_,_,h⟩ := ex
  cases q <;> simp only [Amount, Path.pool, value, Money] at * <;> omega

theorem agrees_iff (b : Book) (i : EventId) (q : Path) :
    b.entries.all (fun l => l.compatible i q) = true ↔ Agrees b i q := by
  rw [List.all_eq_true]
  constructor
  · rintro h old ⟨l,mem,x,s,f⟩ eq
    simpa [Line.compatible,f,eq] using h l mem
  · intro h l mem
    cases f : l.flow <;> simp only [Line.compatible,f] <;> try rfl
    case reimbursement j r x s =>
      by_cases e : j = i
      · subst j
        by_cases eq : r.pool = q.pool
        · simp [h r ⟨l,mem,x,s,f⟩ eq]
        · simp [eq]
      · simp [e]

theorem ledger_iff {b : Book} (bal : Balanced b.terms.principal b)
    {i : EventId} {q : Path} {c : Claim} :
    Ledger.review b i (some q) = .ok c ↔
      ∃ l, b.lookup i = some l ∧ Expense b.terms l q c.holder c.debtor c.limit ∧
      Agrees b i q ∧ b.reimbursed i q.pool ≤ c.limit ∧
      c.source = i ∧ c.path = q ∧ c.recovered = b.reimbursed i q.pool := by
  simp only [Ledger.review, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  constructor
  · intro h
    split at h
    · rename_i l look
      split at h
      · rename_i y bearer
        split at h
        · contradiction
        rename_i pair ent
        obtain ⟨d,m⟩ := pair
        split at h
        · contradiction
        rename_i agree
        split at h
        · contradiction
        rename_i le
        cases Except.ok.inj h
        exact ⟨l,look,(expense_iff bal (Compare.D.findSource look).1 q y d m).mp ⟨bearer,ent⟩,
          (agrees_iff b i q).mp (by simpa using agree),Nat.le_of_not_gt le,rfl,rfl,rfl⟩
      contradiction
    contradiction
  · rintro ⟨l,hit,ex,ag,le,hi,hq,hr⟩
    obtain ⟨bearer,ent⟩ := (expense_iff bal (Compare.D.findSource hit).1 _ _ _ _).mpr ex
    have all := (agrees_iff b i q).mpr ag
    simp only [hit,bearer,ent,all,Nat.not_lt.mpr le, Bool.not_true,Bool.false_eq_true,↓reduceIte]
    rw [← hr,← hi,← hq]

theorem query_iff {p : Rules} {b : Book} (bal : Balanced b.terms.principal b)
    {i : EventId} {q : Path} {c : Claim} :
    query p b i q = .ok c ↔
      Source p b i q c.holder c.debtor c.limit ∧ Agrees b i q ∧
      b.reimbursed i q.pool ≤ c.limit ∧
      c.source = i ∧ c.path = q ∧ c.recovered = b.reimbursed i q.pool := by
  unfold query Model.review
  constructor
  · intro h
    split at h
    · contradiction
    rename_i l hit
    split at h
    · rename_i ok
      obtain ⟨l',look,ex,rest⟩ := (ledger_iff bal).mp h
      cases Option.some.inj (look.symm.trans hit)
      exact ⟨⟨_,hit,(background ..).mp ok,ex⟩,rest⟩
    contradiction
  · rintro ⟨⟨l,hit,ok,ex⟩,rest⟩
    simp only [hit, (background ..).mpr ok, ↓reduceIte]
    exact (ledger_iff bal).mpr ⟨_,hit,ex,rest⟩

end Mixed.E
