import Dogma.AdvanceCommon
set_option autoImplicit false
namespace Dogma.Cession.Cost.Advance.Ongoing




inductive DateRule where | whole | extra
  deriving Repr, DecidableEq

def dates (d : DateRule) (f : Facts) (l : Line) :=
  l.key != f.event.move.id && l.key != f.event.move.key &&
  f.event.move.id != f.event.move.key &&
  f.event.move.date.earlier (if d=.whole then l.start else l.spent) &&
  l.start.through l.spent

def Timing (d : DateRule) (f : Facts) (l : Line) :=
  l.key ≠ f.event.move.id ∧ l.key ≠ f.event.move.key ∧
  f.event.move.id ≠ f.event.move.key ∧
  (if d=.whole then f.event.move.date.earlier l.start=true
   else f.event.move.date.earlier l.spent=true) ∧ l.start.through l.spent=true

theorem dates_iff (d f l) : dates d f l=true ↔ Timing d f l := by
  cases d <;> simp [dates,Timing,and_assoc]

def amount (w0 : DateRule) (v : Reading) (w : Limit) (f : Facts) (l : Line) (t : Moment) :
    Stage → Option Nat
  | .advance => do
    let q ← estimate f l t
    if dates w0 f l && l.performance && t.earlier (deadline l w) && before v f t q.amount
      then some q.amount.estimate else none
  | .incurred => do
    let a ← confirmed f l t
    if dates w0 f l && l.performance && source v f t == .usual && a.caused &&
        (v == .proposal || a.necessary)
      then some (a.charged - a.ordinary) else none



def Entitles (w0 : DateRule) (v : Reading) (w : Limit) (f : Facts) (l : Line) (t : Moment)
    (s : Stage) (n : Nat) : Prop :=
  Timing w0 f l ∧ l.performance = true ∧ Covers v f t ∧ f.special = false ∧
  match s with
  | .advance => v = .proposal ∧ t.earlier (deadline l w) = true ∧
    ∃ q, Estimated f l t q ∧ q.amount.attributed = true ∧
      q.amount.significant = true ∧ 0 < q.amount.estimate ∧ q.amount.estimate = n
  | .incurred => ∃ a, Confirmed f l t a ∧ a.caused = true ∧
      (v = .proposal ∨ a.necessary = true) ∧ a.charged - a.ordinary = n

private theorem gated (p : Prop) [Decidable p] (n k : Nat) :
    (if p then some n else none) = some k ↔ p ∧ n = k := by
  split <;> simp_all

theorem amount_iff (w0 v w f l t s n) :
    amount w0 v w f l t s = some n ↔ Entitles w0 v w f l t s n := by
  cases s with
  | advance =>
    simp only [amount,bind,Option.bind_eq_some,gated,Bool.and_eq_true,
      dates_iff,forecast_iff,(source_iff v f t).1,estimate_iff,Entitles,Option.some.injEq]
    constructor
    · rintro ⟨q,e,⟨⟨⟨d,p⟩,b⟩,r,⟨c,h⟩,_,_,a,g,u⟩,x⟩
      exact ⟨d,p,c,h,r,b,q,e,a,g,u,x⟩
    · rintro ⟨d,p,c,h,r,b,q,e,a,g,u,x⟩
      exact ⟨q,e,⟨⟨⟨d,p⟩,b⟩,r,⟨c,h⟩,e.2.2.2.1,e.2.2.2.2.1,a,g,u⟩,x⟩
  | incurred =>
    simp only [amount,bind,Option.bind_eq_some,gated,Bool.and_eq_true,
      Bool.or_eq_true,beq_iff_eq,dates_iff,(source_iff v f t).1,confirmed_iff,
      Entitles,Option.some.injEq]
    constructor
    · rintro ⟨a,e,⟨⟨⟨⟨d,p⟩,c,h⟩,g⟩,u⟩,x⟩
      exact ⟨d,p,c,h,a,e,g,u,x⟩
    · rintro ⟨d,p,c,h,a,e,g,u,x⟩
      exact ⟨a,e,⟨⟨⟨⟨d,p⟩,c,h⟩,g⟩,u⟩,x⟩


theorem old (v w f l t s) :
    amount .whole v w f l t s = amountAt v w f l t s := by
  cases s <;> rfl

theorem monotone (f : Facts) (l : Line) (p : Timing .whole f l) :
    Timing .extra f l := by
  obtain ⟨a,b,c,h,g⟩ := p
  refine ⟨a,b,c,?_,g⟩
  simp only [if_true,Moment.before_iff] at h
  rw [Moment.through_iff] at g
  simp [Moment.before_iff]
  omega

theorem intact (v w f l t s n) (ok : amountAt v w f l t s=some n) :
    amount .extra v w f l t s=some n := by
  rw [←old,amount_iff] at ok
  rw [amount_iff]
  exact ⟨monotone f l ok.1,ok.2⟩

theorem lateStart (v w) (f : Facts) (l : Line) (t s) (h : f.event.move.date.earlier l.start=true) :
    amount .extra v w f l t s=amountAt v w f l t s := by
  apply Option.eq_of_eq_some
  intro n
  refine ⟨?_,intact v w f l t s n⟩
  rw [amount_iff,←old,amount_iff]
  rintro ⟨⟨a,b,c,_,g⟩,rest⟩
  exact ⟨⟨a,b,c,h,g⟩,rest⟩

end Dogma.Cession.Cost.Advance.Ongoing
