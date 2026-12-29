import Dogma.CoverRefusal
import Dogma.RecoveryReverse




set_option autoImplicit false
namespace Dogma.Redress.Release.Worth.Ending.Options
open Exchange.Batch (Entries seen)

inductive TimeRule where | separate | simultaneous
  deriving Repr,DecidableEq

def tied (a : Act) (xs : Entries) (t : Moment) :=
  a.notice.any fun r => r.time.through t && r.time==a.b.deal.agreed &&
    r.deal==r.what.deal && r.time==r.what.received &&
    (seen xs t).all fun e => e.uid != r.uid && e.time != r.time

def book (a : Act) (xs : Entries) (t : Moment) (d : TimeRule) :=
  a.c.facts.buy==some a.b && (proper a xs t || d==.simultaneous && tied a xs t)

def action (a : Act) (xs : Entries) (t : Moment) (d : TimeRule) :=
  book a xs t d &&
    (a.notice.any fun r => r.time.through t) && Sign.documented (question a) t

theorem strict (a xs t) : action a xs t .separate=decision a xs t := by
  simp [decision,action,book,show (TimeRule.separate==TimeRule.simultaneous)=false from rfl]

theorem distinct (a xs t) : action a xs t .separate=true ↔
    ∃ r, Effective a xs t r := by rw [strict,given]

theorem boundary (a xs t) :
    action a xs t .simultaneous=true ∧ action a xs t .separate=false ↔
      a.c.facts.buy=some a.b ∧ tied a xs t=true ∧ Sign.documented (question a) t=true := by
  cases h : a.notice with
  | none => simp [action,book,tied,h,Option.any]
  | some r =>
    have k : tied a xs t=true → proper a xs t=false ∧
        (a.notice.any fun y => y.time.through t)=true := by
      simp [tied,proper,h,Option.any,Option.all]
      intro e p _ _ _
      simp [p,Moment.earlier];exact p ▸ e
    unfold action book
    cases j : tied a xs t with
    | false =>
      simp [and_assoc]
      exact fun a b c d => ⟨a,b,c,d⟩
    | true =>
      obtain ⟨m,n⟩ := k j
      simp [m,n]

def excludes (a : Act) (xs : Entries) (t : Moment) (d : TimeRule) (i : Inference) :=
  coverEnds i (Sign.reason (question a) t==.yes) (action a xs t d)

structure Version where
  cause : Bool
  entry : Retention.View
  issued : Bool
  left : Bool
  deriving Repr, DecidableEq

def branch (a : Act) (xs : Entries) (t : Moment) (d : TimeRule) (i : Inference)
    (b : Bool) (z : Retention.View) : Version :=
  let q := withCause a b
  ⟨b,z,action q xs t d,!excludes q xs t d i && z.may⟩

def variants (a : Act) (xs : Entries) (t : Moment) (d : TimeRule) (i : Inference)
    (m : Reading) (v : Direction) (p : Evidence) :=
  if book a xs t d then
    a.cause.options.bind fun b =>
      (Retention.paths a.c xs t m v p).map (branch a xs t d i b)
  else []

def result (a xs t d i m v p) :=
  Evidence.conclude (variants a xs t d i m v p) Version.left

theorem plans (a xs t d i m v p w) :
    w∈variants a xs t d i m v p ↔ book a xs t d=true ∧
      a.cause.allows w.cause=true ∧ w.entry ∈ Retention.paths a.c xs t m v p ∧
      w.issued=action (withCause a w.cause) xs t d ∧
      w.left=(!excludes (withCause a w.cause) xs t d i && w.entry.may) := by
  cases w with
  | mk b z u l =>
    cases k : book a xs t d with
    | false => simp [variants,k]
    | true =>
      simp only [variants,k,if_true,Dogma.Joint.collect,Evidence.option_iff,List.mem_map,
        branch,Version.mk.injEq,true_and]
      constructor
      · rintro ⟨j,g,y,e,rfl,rfl,rfl,rfl⟩
        exact ⟨g,e,rfl,rfl⟩
      · rintro ⟨g,e,rfl,rfl⟩
        exact ⟨b,g,z,e,rfl,rfl,rfl,rfl⟩

theorem options (a xs t d i m v p b) :
    (result a xs t d i m v p).allows b=true ↔
    ∃ w∈variants a xs t d i m v p,w.left=b := Evidence.conclude_iff ..

theorem single (a xs t d i m v p w) (h : w∈variants a xs t d i m v p)
    (yes : w.left=true) :
    w.issued=false ∧ w.entry.account.covered=false ∧
    w.entry.account.nature=true ∧ w.entry.account.reciprocal=.pass ∧
    (w.entry.net=false ∨ Retention.returned a.c xs t=0) := by
  obtain ⟨_,_,e,posted,left⟩ := (plans ..).mp h
  rw [left] at yes
  simp [excludes,coverEnds] at yes
  exact ⟨posted.trans yes.1.1, ((Retention.answers _ _ _ _ _ _ w.entry.account
    w.entry.net w.entry.may).mp e).2.2.mp yes.2⟩

end Dogma.Redress.Release.Worth.Ending.Options
