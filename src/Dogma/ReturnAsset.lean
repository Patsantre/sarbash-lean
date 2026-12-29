import Dogma.BackingReview
set_option autoImplicit false
namespace Dogma.Backing.Return.AssetReturn
open Obligations.Security




def ledger (a : Lane) (t : Moment) :=
  Trace.ordered a.deliveries && a.terms.debtor != a.terms.creditor &&
  a.terms.conduct== .doAct && within a t && a.terms.basis==.agreement &&
  a.deliveries.all (fun e => !e.time.through t || within a e.time)

def Valid (a : Lane) (t : Moment) :=
  Trace.Admissible a.deliveries ∧ a.terms.debtor ≠ a.terms.creditor ∧
  a.terms.conduct=.doAct ∧ Allocated a t ∧ a.terms.basis=.agreement ∧
  ∀ e ∈ a.deliveries, e.time.through t=true → Allocated a e.time

theorem ledger_iff (a t) : ledger a t=true ↔ Valid a t := by
  simp only [ledger,Valid,Trace.ordered_iff,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
    List.all_eq_true,within_iff,Bool.or_eq_true,Bool.not_eq_true,and_assoc]
  have law (x : Bool) (P : Prop) : ((!x)=true ∨ P) ↔ (x=true → P) := by cases x <;> simp
  simp only [law]

structure Request where
  lane : Lane
  cut : Moment
  deadline : Moment
  inKind : Option Bool
  property : Option Bool
  related : Option Bool
  note : Certificate

def origin (r : Request) (n : Nat) : Debt :=
  let b := r.lane.terms
  ⟨b.key,b.debtor,b.creditor,.restitution,n,
    if r.deadline.through r.cut then n else 0,by split <;> simp⟩

def duty (r : Request) : Option Debt :=
  if ledger r.lane r.cut && r.inKind==some true then
    some (origin r (received r.lane r.cut - paid r.lane r.cut))
  else none

def Claim (r : Request) (p : Debt) :=
  Valid r.lane r.cut ∧ r.inKind=some true ∧ p.id=r.lane.terms.key ∧
  p.debtor=r.lane.terms.debtor ∧ p.creditor=r.lane.terms.creditor ∧
  p.basis=.restitution ∧ p.balance+paid r.lane r.cut=received r.lane r.cut ∧
  p.due=(if r.deadline.through r.cut then p.balance else 0)

theorem duty_iff (r : Request) (p : Debt) : duty r=some p ↔ Claim r p := by
  unfold duty
  split
  next h =>
    simp only [Bool.and_eq_true, ledger_iff, beq_iff_eq] at h
    have w := (within_iff ..).mpr h.1.2.2.2.1
    simp only [within,decide_eq_true_eq] at w
    simp only [Claim,h.1,h.2,true_and,Option.some.injEq]
    constructor
    · rintro rfl
      simp only [origin, true_and, and_true]
      exact Nat.sub_add_cancel w.1
    · cases p
      simp only [origin,Position.mk.injEq]
      rintro ⟨rfl,rfl,rfl,rfl,h1,h2⟩
      have eq := Nat.sub_eq_of_eq_add (Eq.symm h1)
      simp [eq,h2]
  next h =>
    simp only [Bool.and_eq_true,ledger_iff,beq_iff_eq] at h
    exact iff_of_false (by simp) (fun x => h ⟨x.1,x.2.1⟩)

theorem prior (r : Request) (kind : r.inKind=some true)
    (asset : Asset r.lane.terms.object) (m : Nat) :
    duty r=position r.lane r.cut false m r.deadline := by
  apply Option.eq_of_eq_some
  intro p
  rw [duty_iff,reclaimed]
  simp [Claim,kind,Good,asset,Valid]

theorem oneWay (r : Request) (p : Debt) (x : Item Delivery)
    (ok : duty r=some p) (gave : Qualifies (issue r.lane.terms) x) :
    ¬ Qualifies r.lane.terms x := by
  intro h
  exact ((duty_iff ..).mp ok).1.2.1 (h.2.2.1.1.trans gave.2.2.1.1.symm)

end Dogma.Backing.Return.AssetReturn
