import Dogma.GuaranteeDefaultPrice



set_option autoImplicit false
namespace Dogma.Guarantee.Ceiling.Delay.Court
open Review.Parcel (credited before linked consistent)
open Ledger (History Payment)
def sum : List (Item Dogma.Delivery) → Nat
  | [] => 0
  | e::es => e.what.units + sum es

theorem adds (p : Item Payment → Bool) (es : History) :
    sum ((es.filter p).map convert) = Ledger.total p es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases u : p e <;> simp [List.filter,u,sum,convert,Ledger.total,ih]

theorem oneSum (x t) : sum (payments x t)=credited (record x) t x.paid :=
  adds _ _

theorem keep (z t u) (h : Moment.through z t=true) (g : Moment.through t u=true) :
    z.through u=true := by
  simp only [Moment.through_iff] at *
  omega

theorem allMoney (x t es) :
    credited x t es=Ledger.total (linked x t) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have k : e.time.through t=false → linked x t e=false := by
      intro n; simp [linked,Ledger.applyTo,Ledger.allowed,n]
    unfold credited before at *
    cases u : e.time.through t
    · simp [List.filter,u,Ledger.total,k u,ih]
    · simp [List.filter,u,Ledger.total,ih]

theorem later (x t u es) (h : Moment.through t u=true) :
    credited x t es ≤ credited x u es := by
  rw [allMoney,allMoney]
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    have a : linked x t e=true → linked x u e=true := by
      simp only [linked,Ledger.post_iff]
      exact fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,
        keep _ _ _ p.2.2.2.2.2.2.1 h,p.2.2.2.2.2.2.2⟩
    cases p : linked x t e
    · simp only [Ledger.total,p,Bool.false_eq_true,if_false];omega
    · simp only [Ledger.total,p,a p,if_true];omega

theorem recovers {x v t q n b} (h : enforce x v t q=some (n,b)) :
    n=b ∧ n+sum (payments x t)=x.request.requested := by
  obtain ⟨s,w,g,_,_,c,p,m,rfl,rfl⟩ := (execution ..).mp h
  obtain ⟨_,_,a,rfl,u⟩ := (balance _ _ _ _) m
  obtain ⟨_,_,k,rfl,d⟩ := (balance _ _ _ _) s
  have i : q.suit.submitted.through q.enforceable=true := by simp [Moment.through,w]
  have y := later (record x) _ _ x.paid (keep _ _ _ i g)
  rw [oneSum]
  exact ⟨(Nat.min_eq_left (by omega)).symm,u⟩

theorem common {x v t q n b} (h : enforce x v t q=some (n,b)) (d r f) :
    ∃ more, figure x t v d r f=some (b,more) := by
  have same := (recovers h).1
  obtain ⟨_,_,_,_,_,_,p,m,rfl,rfl⟩ := (execution ..).mp h
  obtain ⟨w,i,l,a,u,_,rfl⟩ := (protected_iff ..).mp m
  rw [←same]
  exact ⟨account x w t d r f,by simp [figure,u]⟩

inductive Survival where | preserved | endsWithDocument
  deriving DecidableEq



def after (x : Case) (v : Review.Span) (t : Moment) (q : Judgment) (s : Survival) := do
  let _ ← enforce x v q.enforceable q
  if q.enforceable.through t && decide (x.d.text.last<t.day) &&
      consistent (record x) t x.chosen x.paid then
    let n := x.request.requested - credited (record x) t x.paid
    some (n,if s=Survival.preserved then n else 0)
  else none

theorem after_iff (x v t q s n b) : after x v t q s=some (n,b) ↔
    (∃ i j, enforce x v q.enforceable q=some (i,j)) ∧
    q.enforceable.through t=true ∧ x.d.text.last<t.day ∧
    consistent (record x) t x.chosen x.paid=true ∧
    (x.request.requested-credited (record x) t x.paid)=n ∧
    (if s=Survival.preserved then n else 0)=b := by
  cases a : enforce x v q.enforceable q with
  | none => simp [after,a]
  | some b' =>
    obtain ⟨i,j⟩ := b'
    simp [after,a,and_assoc];intros;subst n;rfl

theorem left {x v t q s n b} (h : after x v t q s=some (n,b)) :
    b≤n ∧ n≤q.awarded ∧ n+sum (payments x t)=x.request.requested := by
  obtain ⟨⟨i,j,e⟩,k,_,w,rfl,rfl⟩ := (after_iff ..).mp h
  obtain ⟨r,a⟩ := recovers e
  have m := (noSecond _ _ _ _ _ _) e
  have u := later (record x) _ _ x.paid k
  have l : credited (record x) t x.paid≤x.request.requested := by
    have o := (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp w).1
    exact of_decide_eq_true o.2
  rw [oneSum] at a ⊢
  split <;> omega
end Dogma.Guarantee.Ceiling.Delay.Court
