import Dogma.LoanChecks




set_option autoImplicit false
namespace Dogma.Receipt.Challenge

structure Proof where
  subject : Bond
  author : Person
  deed : DebtPaper
  position : Location
  submitted : Moment
  decision : Option (Moment × Evidence)
  deriving Repr, DecidableEq

def evidence (b : Bond) (d : DebtPaper) (x : Location) (t : Moment) (p : Proof) :=
  if p.subject==b && p.author==b.creditor && p.deed==d && p.position==x &&
      x.found.through p.submitted then
    match p.decision with
    | none => Evidence.unknown
    | some (u,v) => if p.submitted.through u && u.through t then v else .unknown
  else .unknown

def Decided (b : Bond) (d : DebtPaper) (x : Location) (t : Moment) (p : Proof) (v : Evidence) :=
  p.subject=b ∧ p.author=b.creditor ∧ p.deed=d ∧ p.position=x ∧
  x.found.through p.submitted=true ∧
  ∃ u, p.decision=some (u,v) ∧ p.submitted.through u=true ∧ u.through t=true

theorem considered (b d x t p v) (k : v≠Evidence.unknown) :
    evidence b d x t p=v ↔ Decided b d x t p v := by
  have test (g : Bool) (w : Evidence) :
      (if g then w else .unknown)=v ↔ g=true ∧ w=v := by
    cases g <;> simp [Ne.symm k]
  unfold evidence Decided
  rw [test]
  cases p.decision with
  | none => simp [Ne.symm k]
  | some y =>
    cases y
    simp only [test]
    simp [and_assoc,and_comm,and_left_comm]

def read (b d x t p) := weight b d x t (evidence b d x t p)

theorem defeats (b d x t p) : read b d x t p=.rebutted ↔
    Paper b d x t ∧ x.heldBy=b.debtor ∧ Decided b d x t p .yes := by
  rw [read,rebuttal_iff,considered _ _ _ _ _ _ (by decide)]

theorem absent (b d x t p) : read b d x t p=.presumedEnded ↔
    Paper b d x t ∧ x.heldBy=b.debtor ∧ ¬Decided b d x t p .yes ∧
      ¬Decided b d x t p .conflict := by
  rw [read,presumption_iff,←considered _ _ _ _ _ _ (by decide),
    ←considered _ _ _ _ _ _ (by decide)]
  cases evidence b d x t p <;> simp

theorem usual (b d x t v) : weight b d x t v=.typicalUnpaid ↔
    Paper b d x t ∧ x.heldBy=b.creditor := by
  by_cases h : Paper b d x t
  · have n := h.1.2.2.2.1
    have same := (paper_iff ..).mpr h
    by_cases m : x.heldBy=b.debtor
    · cases v <;> simp [weight,same,h,m,n]
    · simp [weight,same,h,m]
  · have no : samePaper b d x t=false := by rw [← Bool.not_eq_true,paper_iff]; exact h
    simp [weight,no,h]

open Bilateral.History

structure Original where
  bond : Bond
  token : DebtPaper
  deriving Repr, DecidableEq

def file (h : History) (d : Original) (x : Location) (p : Proof) := do
  let z ← inspect .exactAmount h
  if d.bond==z.base && h.file.issue.time.through d.token.atTime &&
      h.payment.time.through x.found && d.token.number != h.file.issue.uid &&
      (steps h).all (fun e => e.uid != d.token.number) &&
      h.file.terms.all (fun (k : Item Bilateral.LoanTerms) => k.uid != d.token.number) then
    return (z.after,read z.base d.token x h.cut p)
  else none

theorem actual (h d x p u v) (a : file h d x p=some (u,v)) :
    ∃ z, Linked .exactAmount h z ∧ d.bond=z.base ∧ z.after=u ∧
     read d.bond d.token x h.cut p=v ∧
     u.openAmount + h.payment.what.units=z.prior.openAmount := by
  simp only [file,bind,Option.bind_eq_some,pure] at a
  obtain ⟨z,c,a⟩ := a
  split at a
  · next k =>
    simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at k
    cases a
    exact ⟨z,(inspect_iff ..).mp c,k.1,rfl,by rw [k.1],(reduced _ _ _ c).1⟩
  · cases a

theorem unchanged (h d x p q u v) (a : file h d x p=some (u,v)) :
    file h d x q=some (u,read d.bond d.token x h.cut q) := by
  simp only [file,bind,Option.bind_eq_some,pure] at a ⊢
  obtain ⟨z,c,a⟩ := a
  refine ⟨z,c,?_⟩
  split at a
  · next k =>
    cases a
    rw [if_pos k]
    have i := k
    simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at i
    rw [i.1]
  · cases a

end Dogma.Receipt.Challenge
