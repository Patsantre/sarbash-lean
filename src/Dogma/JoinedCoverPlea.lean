import Dogma.JoinedCoverCarry
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments.Backstop
open Cession Offset
open Dogma.Personal

open Obligations.Surety (Limitation)




structure Ticket where
  deal : Deal
  debt : Key
  security : Key
  debtor : Person
  provider : Person
  holder : Person
  filedAt : Moment
  asOf : Moment
  deriving DecidableEq, Repr

def ticket (f : Events) : Ticket :=
  ⟨f.principal.deal,f.principal.key,f.security.key,f.principal.debtor,f.security.provider,
    f.sale.buyer,f.court.filed,f.observed⟩

structure Inquiry where
  caseId : Ticket
  personal : Limitation
  borrowed : Limitation

inductive Status where | missing | unrelated | ready deriving DecidableEq, Repr

def status (f : Events) : Option Inquiry → Status
  | none => .missing
  | some a => if a.caseId = ticket f then .ready else .unrelated

def Unopposed (x : Inquiry) :=
  x.personal ≠ .expiryPleadedBySurety ∧ x.borrowed ≠ .expiryPleadedBySurety

def defence (f : Events) (p : Plan) (x : Inquiry) (n : Nat) : Plea.Defence :=
  ⟨true, f.presented p, true, x.personal, x.borrowed, n⟩



def collectible (f : Events) (p : Plan) (y : Conclusion) (x : Option Inquiry) : Option Nat :=
  match x with
  | none => none
  | some a =>
    if a.caseId = ticket f then
      (current f p y).map (fun n => Plea.allow (defence f p a n) f.court.amount 0)
    else none

theorem rightAmount (b p y a) (h : (p,y) ∈ (evaluate b).decisions) (n : Nat) :
    collectible b.original p y (some a) = some n ↔
      a.caseId = ticket b.original ∧
      ((Unopposed a ∧ n = y.preserved) ∨ (¬ Unopposed a ∧ n = 0)) := by
  have hp := kept b p y h
  rw [(adjusted b p y h).1] at hp
  change some (filed _ _ _) = some _ at hp
  have k := (Option.some.inj hp).symm
  simp only [collectible]
  by_cases g : a.caseId = ticket b.original
  · rw [if_pos g,(adjusted b p y h).1]
    change some (Plea.allow _ _ _) = some _ ↔ _
    unfold filed at k
    rw [k]
    unfold Unopposed
    by_cases u : a.personal ≠ .expiryPleadedBySurety ∧ a.borrowed ≠ .expiryPleadedBySurety <;>
      cases e : b.original.presented p <;> simp [Plea.allow,defence,e,g,u] <;> try apply eq_comm
  · simp [g]

theorem available_iff (b p y a n) (h : (p,y) ∈ (evaluate b).decisions) (pos : 0 < n) :
    (∃ u, collectible b.original p y (some a) = some u ∧ n ≤ u) ↔
    a.caseId = ticket b.original ∧ b.original.InTime ∧ Unopposed a ∧
      n ≤ b.original.court.amount ∧ n ≤ afterSetoff b.original p y ∧ n ≤ y.written := by
  constructor
  · rintro ⟨u,w,q⟩
    obtain ⟨id,⟨z,rfl⟩|⟨_,rfl⟩⟩ := (rightAmount b p y a h _).mp w
    · have x : b.original.InTime := by
        apply Classical.byContradiction
        intro e
        rw [missed b p y h e] at q
        exact (Nat.not_le_of_gt pos) q
      rw [beforeClose b p y h x] at q
      exact ⟨id,x,z,by omega,by omega,by omega⟩
    · exact False.elim ((Nat.not_le_of_gt pos) q)
  · rintro ⟨id,x,z,r,j,k⟩
    exact ⟨y.preserved,(rightAmount b p y a h _).mpr ⟨id,Or.inl ⟨z,rfl⟩⟩,
      by rw [beforeClose b p y h x]; omega⟩

theorem sameCase (b p y a) (h : (p,y) ∈ (evaluate b).decisions) :
    (collectible b.original p y a).isSome = true ↔ status b.original a = .ready := by
  cases a with
  | none => simp [status,collectible]
  | some a =>
    by_cases g : a.caseId = ticket b.original <;>
      simp [status,collectible,g,(adjusted b p y h).1]

end Dogma.Joined.Payments.Backstop
