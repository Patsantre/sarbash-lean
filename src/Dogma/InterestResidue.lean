import Dogma.InterestWindow



set_option autoImplicit false
namespace Dogma.Overdue.Period.Residue
open GroundProof
open PublicationFile (Papers)
open Interest (InterestDue)

inductive Stated where | original | balance | available deriving DecidableEq, Repr

def remaining (c : Case) := Overlap.atStart c.book c.fact.evidence.time

def document (v : Stated) (c : Case) :=
  let b := c.fact.debt
  let r := c.fact.evidence.what
  let a := c.book.reason.cause
  if v == .original then supports b a r else
  match a,r with
  | .retention,.held n e =>
    e == .no && decide (0<remaining c) &&
      (if v == .available then decide (remaining c≤n) else remaining c == n)
  | .evasion,.returnDue n e =>
    e == .yes && decide (0<remaining c) && remaining c == n
  | _,_ => supports b a r

def checkAt (v : Stated) (c : Case) :=
  let f := c.fact
  let l := c.book
  f.debt==l.reason.debt && f.evidence.deal==f.debt.deal && f.decision != f.evidence.uid &&
  f.evidence.time.through f.dated && f.dated.through c.asOf &&
  f.first==l.reason.first && f.first.any (fun d => chronology l f d && decide (d≤c.asOf.day)) &&
  document v c && l.payments.all (fun e => e.uid != f.decision && e.uid != f.evidence.uid)

def known (v : Stated) (c : Case) :=
  checkAt v c && begins .presumed c.book.reason==some c.start.day &&
    (onset c.book c.fact).any (·.through c.start) && c.start.through c.fact.dated &&
    decide (c.start.day≤c.throughDay ∧ c.throughDay≤c.asOf.day ∧ c.throughDay≤c.book.complete) &&
    Trace.ordered c.book.payments && decide (0<Overlap.atStart c.book c.start)

def Stands (v : Stated) (c : Case) :=
  let f := c.fact
  let l := c.book
  f.debt=l.reason.debt ∧ f.evidence.deal=f.debt.deal ∧ f.decision≠f.evidence.uid ∧
    f.evidence.time.through f.dated=true ∧ f.dated.through c.asOf=true ∧
    f.first=l.reason.first ∧ (∃ d, f.first=some d ∧ Chronological l f d ∧ d≤c.asOf.day) ∧
    document v c=true ∧ (∀ e ∈ l.payments, e.uid≠f.decision ∧ e.uid≠f.evidence.uid) ∧
    begins .presumed l.reason=some c.start.day ∧
    (∃ t, onset l f=some t ∧ t.through c.start=true) ∧ c.start.through f.dated=true ∧
    c.start.day≤c.throughDay ∧ c.throughDay≤c.asOf.day ∧ c.throughDay≤l.complete ∧
    Trace.Admissible l.payments ∧ 0<Overlap.atStart l c.start

theorem known_iff (v c) : known v c=true ↔ Stands v c := by
  have someFact {α : Type} (x : Option α) (p : α → Bool) :
      x.any p=true ↔ ∃ a, x=some a ∧ p a=true := by cases x <;> simp [Option.any]
  simp only [known,checkAt,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,someFact,chronology_iff,
    decide_eq_true_eq,List.all_eq_true,Trace.ordered_iff,Stands,and_assoc]

theorem held (c : Case) (n a) (v : Stated) (u : v≠.original)
    (r : c.book.reason.cause=.retention) (e : c.fact.evidence.what=.held n a) :
    document v c=true ↔ a=.no ∧ 0<remaining c ∧
      (if v=.available then remaining c≤n else remaining c=n) := by
  cases v <;> simp_all [document,and_assoc]

theorem avoidance (c : Case) (n a) (v : Stated) (u : v≠.original)
    (r : c.book.reason.cause=.evasion) (e : c.fact.evidence.what=.returnDue n a) :
    document v c=true ↔ a=.yes ∧ 0<remaining c ∧ remaining c=n := by
  cases v <;> simp_all [document,and_assoc]

theorem prior (v c) (h : known v c=true)
    (r : c.book.reason.cause=.retention ∨ c.book.reason.cause=.evasion) :
    c.fact.evidence.time.through c.start=true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨t,u,w⟩,_⟩ := (known_iff ..).mp h
  rcases r with r|r <;> simp [onset,triggered,r] at u <;> exact u.symm ▸ w

def quote (q v c u f y w) :=
  if known q c then price (principal v c u)
    (PublicationFile.rate c.book.reason.debt c.asOf f) c.start.day (count c) y w
  else none

theorem same (v c u f y w) : quote .original v c u f y w=bill v c u f y w := rfl

theorem quoted (q v c u f y w n) :
    quote q v c u f y w=some n ↔ Stands q c ∧
    ∃ k, InterestDue (principal v c u)
     (scale y w (PublicationFile.rate c.book.reason.debt c.asOf f)) c.start.day (count c) k ∧
     0<10000*y ∧ n*(10000*y)≤k+10000*y/2 ∧ k+10000*y/2<(n+1)*(10000*y) := by
  rw [←known_iff]
  rw [quote,Defects.if_result,computed]


theorem once (q c) (v : Injury.Reading) (u : Nat → Evidence)
    (ok : known q c=true) (d : c.fact.evidence.time=c.start)
    (run : shortened v c.book.limit c.start.day=false) (li : u c.start.day=.yes) :
    principal v c u c.start.day=some (remaining c) ∧
    ∃ n, Received c.book.reason.debt c.start c.book.payments n ∧
      n+remaining c=c.book.reason.debt.units := by
  obtain ⟨_,_,_,_,_,_,_,_,_,start,_,_,x,_,y,seq,a⟩ := (known_iff ..).mp ok
  have b : delivered c.book c.start.day ≤ volume c.book.reason.debt c.start c.book.payments :=
    Overlap.prior c.book.reason.debt c.start c.book.payments
  unfold remaining
  rw [d]
  constructor
  · have e : Overlap.atStart c.book c.start ≤ openAmount c.book c.start.day := by
      unfold Overlap.atStart openAmount
      omega
    apply (balance v c u c.start.day _ a).mpr
    refine ⟨openAmount c.book c.start.day,Nat.lt_of_lt_of_le a e,?_,by simp [Nat.min_eq_right e]⟩
    exact ⟨_,start,seq,Nat.le_trans x y,Nat.le_refl _,run,li,delivered c.book c.start.day,
      (received_iff ..).mp rfl,rfl⟩
  · refine ⟨_,(received_iff ..).mp rfl,?_⟩
    unfold Overlap.atStart at *
    omega
end Dogma.Overdue.Period.Residue
