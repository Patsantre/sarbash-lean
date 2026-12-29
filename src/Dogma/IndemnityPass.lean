import Dogma.RiskCompanyVote
import Dogma.RiskSiteBook



set_option autoImplicit false
namespace Dogma.Indemnify.Title.Pass

structure Case where
  reading : Indemnify.Syntax
  location : Location
  file : Title.File
  window : Window
  deriving Repr, DecidableEq

abbrev Payments := List (Item Delivery)

def dossier (c : Case) (es : Payments) : Ballots.Vote.File :=
  ⟨c.file.terms, c.file.cause, c.window, c.file.ballot, c.file.damage, es⟩


def voting : Risk → Bool
  | .vote .. => true
  | _ => false

def paper (c : Case) :=
  if voting c.file.terms.risk then
    c.file.ballot.any fun r =>
      Ballots.identified c.window c.file.terms c.file.cause r &&
      upset c.file.terms r.choice
  else true

def BallotFact (c : Case) :=
  voting c.file.terms.risk = true →
    ∃ r, c.file.ballot = some r ∧
      Ballots.Identified c.window c.file.terms c.file.cause r ∧
      upset c.file.terms r.choice = true

theorem paper_iff (c) : paper c = true ↔ BallotFact c := by
  cases v : voting c.file.terms.risk <;> cases b : c.file.ballot <;>
    simp [paper, BallotFact, v, b, Option.any, Ballots.identified_iff]

def directLoss (c : Case) :=
  own .direct c.file.damage.subject && c.file.damage.restored == 0 &&
  decide (0 < c.file.damage.gross)



def duty (c : Case) : Option Nat := do
  let f := c.file
  let n ← obligationAmount c.reading c.location c.window f.terms f.cause [f.damage] .afterReturns
  if directLoss c && paper c && Ballots.Vote.eligibleExpense (dossier c []) &&
      c.window.cut.through c.window.seen && decide (0 < n)
    then some n else none

def Due (c : Case) (n : Nat) :=
  0 < n ∧ occurs c.reading c.location c.file.terms c.file.cause c.window.cut = true ∧
  c.window.cut.through c.window.seen = true ∧ directLoss c = true ∧ BallotFact c ∧
  matching .direct c.file.terms c.file.cause c.file.damage = true ∧
  Indemnify.supported c.file.cause c.window.seen c.file.damage = true ∧
  mature c.window.cut c.window.extending c.file.damage = true ∧
  Indemnify.amount c.window c.file.terms c.file.cause [c.file.damage] .afterReturns = some n

theorem duty_iff (c n) : duty c = some n ↔ Due c n := by
  simp only [duty, bind, Option.bind_eq_some, Defects.if_result, Bool.and_eq_true,
    decide_eq_true_eq, Option.some.injEq, paper_iff, Ballots.Vote.eligibleExpense,
    dossier, and_assoc]
  constructor
  · rintro ⟨_, h, d, b, m, s, t, w, pos, rfl⟩
    obtain ⟨a,q⟩ := (positive _ _ _ _ _ _ _ _ pos).mp h
    exact ⟨pos,a,w,d,b,m,s,t,q⟩
  rintro ⟨pos,a,w,d,b,m,s,t,q⟩
  exact ⟨n,(positive _ _ _ _ _ _ _ _ pos).mpr ⟨a,q⟩,d,b,m,s,t,w,pos,rfl⟩



structure Books where
  agreed : Nat
  received : Nat
  contract : Account
  cover : Account
  deriving Repr, DecidableEq

def post (loss n k : Nat) : Books := ⟨n,k,settle n k,settle (min n loss) k⟩

def inTime (c : Case) (es : Payments) :=
  Trace.ordered es && es.all fun e =>
    !(obligation c.file.terms 0).direct e || c.file.damage.since.through e.time

def Timely (c : Case) (es : Payments) :=
  Trace.Admissible es ∧ ∀ e ∈ es, Qualifies (obligation c.file.terms 0) e →
    c.file.damage.since.through e.time = true

theorem inTime_iff (c es) : inTime c es = true ↔ Timely c es := by
  simp only [inTime, Timely, Trace.ordered_iff, List.all_eq_true, ← direct_iff, Bool.and_eq_true]
  constructor
  · rintro ⟨o,h⟩
    refine ⟨o, fun e he a => ?_⟩
    simpa [a] using h e he
  rintro ⟨o,h⟩
  refine ⟨o,fun e he => ?_⟩
  cases a : (obligation c.file.terms 0).direct e
  · simp
  simpa [a] using h e he a

def books (c : Case) (es : Payments) : Option Books := do
  let n ← duty c
  if inTime c es then
    some (post c.file.damage.gross n (volume (obligation c.file.terms n) c.window.cut es))
  else none

def Ledger (c : Case) (es : Payments) (b : Books) :=
  Due c b.agreed ∧ Timely c es ∧
  Received (obligation c.file.terms b.agreed) c.window.cut es b.received ∧
  Balances b.agreed b.received b.contract ∧
  Balances (min b.agreed c.file.damage.gross) b.received b.cover

theorem books_iff (c es b) : books c es = some b ↔ Ledger c es b := by
  rcases b with ⟨n,k,s,t⟩
  simp only [books, bind, Option.bind_eq_some, Defects.if_result, Option.some.injEq,
    post, Books.mk.injEq, Ledger, ← settle_iff, ← received_iff, duty_iff, inTime_iff]
  constructor
  · rintro ⟨_,d,i,rfl,rfl,rfl,rfl⟩
    exact ⟨d,i,rfl,rfl,rfl⟩
  rintro ⟨d,i,rfl,rfl,rfl⟩
  exact ⟨_,d,i,rfl,rfl,rfl,rfl⟩

theorem before (c n) :
    books c [] = some (post c.file.damage.gross n 0) ↔ Due c n := by
  rw [books_iff]
  exact ⟨fun h => h.1, fun h => ⟨h,⟨.nil,by simp⟩,.start,
    (settle_iff ..).mp rfl,(settle_iff ..).mp rfl⟩⟩

theorem outside (c : Case) (h : eligible c.reading c.location c.file.terms.group = false) :
    duty c = none ∧ ∀ es, books c es = none := by
  have z : duty c = none := by
    cases a : duty c with
    | none => rfl
    | some n =>
      have q := (duty_iff ..).mp a
      exact False.elim (by simpa [occurs,h] using q.2.1)
  exact ⟨z,fun es => by simp [books,z]⟩



theorem vote_iff (c : Case) (es n k) (v : voting c.file.terms.risk = true)
    (d : directLoss c = true) (p : 0 < n) :
    books c es = some (post c.file.damage.gross n k) ↔
    Ballots.Vote.issue (dossier c es) c.reading c.location = .owed n k (n-k) (k-n) := by
  rw [books_iff, Ballots.Vote.amount_iff]
  simp only [Ledger, post, Due, BallotFact, v, d, p, true_implies, true_and,
    ← settle_iff, and_true, ← inTime_iff, inTime, Ballots.Vote.Payable,
    Ballots.Vote.Due, Ballots.Vote.prepared, Ballots.Vote.eligibleExpense,
    Ballots.Vote.evaluate, dossier, Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨a,w,b,m,s,t,q,o,i,r⟩
    exact ⟨((event ..).mp a).1,a,w,o,i,b,m,s,t,q,r⟩
  rintro ⟨_,a,w,o,i,b,m,s,t,q,r⟩
  exact ⟨a,w,b,m,s,t,q,o,i,r⟩



theorem amounts (c es b) (h : books c es = some b) :
    b.contract.credited = min b.agreed b.received ∧
    b.contract.openAmount = b.agreed - b.received ∧
    b.contract.extra = b.received - b.agreed ∧
    b.cover.credited = min c.file.damage.gross b.contract.credited ∧
    b.cover.openAmount = min b.agreed c.file.damage.gross - b.received ∧
    b.cover.extra = b.contract.extra + (b.contract.credited - c.file.damage.gross) ∧
    (b.contract.extra = 0 ↔ b.received ≤ b.agreed) ∧
    (b.cover.credited = c.file.damage.gross ↔
      c.file.damage.gross ≤ b.agreed ∧ c.file.damage.gross ≤ b.received) := by
  obtain ⟨_,_,_,u,v⟩ := (books_iff ..).mp h
  rw [← (settle_iff ..).mpr u, ← (settle_iff ..).mpr v]
  simp only [settle]
  repeat' first | apply And.intro | apply Iff.intro | trivial | omega

end Dogma.Indemnify.Title.Pass
