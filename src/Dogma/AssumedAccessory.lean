import Dogma.SuretyNotice
import Dogma.AssumedRoll



set_option autoImplicit false
namespace Dogma.Assumption.Protection.Backup
open Obligations.DebtAssumption
open Defence (Time)
open Life.Surety
open Cession.Archive (clock)
abbrev Security := SecurityFile Key Person
abbrev Grant := Permission Key Person

structure File where
  record : Defence.File
  security : Security
  atTime : Moment
  seen : Moment

def whenAt (x : File) := clock x.atTime
def through (x : File) := clock x.seen
def current (x : File) :=
  Roll.useCase x.record (whenAt x) (x.record.atTime (whenAt x) (through x))

theorem entered (x v) : current x=.ok v ↔
    Roll.AtDate x.record (whenAt x) ∧ x.record.atTime (whenAt x) (through x)=.ok v :=
  Roll.get ..
def original (x : File) :=
  x.record.securityAt x.security (whenAt x) (through x)

structure Point where
  changed : Time
  owes : Bool
  old : Bool
  balance : Nat
  limit : Nat
  deriving DecidableEq

def linked (x : File) (d : Time) :=
  let b := x.security
  let r := x.record.agreement.ref
  b.ref==r && b.instrument.securedId==r.debt && b.instrument.effective &&
    b.provider != r.original && b.provider != r.incoming && b.provider != r.creditor &&
    !d.before b.validFrom && !(whenAt x).before d && !b.ended.any (fun e => !(whenAt x).before e) &&
    ((b.instrument.method==.surety && b.asset.isNone) ||
     (b.instrument.method==.pledge && b.asset.isSome))

def Tied (x : File) (d : Time) :=
  let b := x.security
  let r := x.record.agreement.ref
  b.ref=r ∧ b.instrument.securedId=r.debt ∧ b.instrument.effective=true ∧
    b.provider≠r.original ∧ b.provider≠r.incoming ∧ b.provider≠r.creditor ∧
    d.before b.validFrom=false ∧ (whenAt x).before d=false ∧
    (∀ e,b.ended=some e → (whenAt x).before e=true) ∧
    ((b.instrument.method=.surety ∧ b.asset=none) ∨
     (b.instrument.method=.pledge ∧ ∃ id,b.asset=some id))

theorem connected (x d) : linked x d=true ↔ Tied x d := by
  cases h : x.security.ended <;> cases g : x.security.asset <;>
   simp [linked,Tied,h,g,Option.any,and_assoc]

def uninterrupted (old : Bool) (late : Bool) (m : LateRefusal) : Option Bool :=
  if late then match m with
    | .noInterruption => some old
    | .priorReleaseEffective => some false
    | .unresolved => none
  else some old

theorem refusal (old late v) :
    (uninterrupted old late v=some true ↔ old=true ∧ (late=false ∨ v=.noInterruption)) ∧
    (uninterrupted old late v=none ↔ late=true ∧ v=.unresolved) := by
  cases old <;> cases late <;> cases v <;> decide

def bound (b : Security) (n : Nat) := b.instrument.principalLimit.elim n (min n)

theorem balance (b n) :
    bound b n≤n ∧ (∀ k,b.instrument.principalLimit=some k → bound b n≤k) ∧
    (bound b n=n ∨ b.instrument.principalLimit=some (bound b n)) := by
  cases h : b.instrument.principalLimit <;> simp [bound,h] <;> omega

def point (x : File) : Option Point := do
  let .ok (s,d) := current x | none
  let some h := d.effective | none
  guard (d.finding==.transferred && d.mode.owesIncoming && linked x h)
  let .ok before := x.record.agreement.decide x.record.facts h (through x) | none
  let old ← uninterrupted d.mode.owesOriginal
    (d.releaseDeclined && before.mode==.replacement) x.security.lateRefusal
  return ⟨h,d.mode.owesOriginal,old,s.account.remaining,bound x.security s.account.remaining⟩

def Valid (x : File) (p : Point) :=
  ∃ s d a,current x=.ok (s,d) ∧ d.effective=some p.changed ∧
    d.finding=.transferred ∧ d.mode.owesIncoming=true ∧ Tied x p.changed ∧
    x.record.agreement.decide x.record.facts p.changed (through x)=.ok a ∧
    uninterrupted d.mode.owesOriginal (d.releaseDeclined && a.mode==.replacement)
      x.security.lateRefusal=some p.old ∧ p.owes=d.mode.owesOriginal ∧
    p.balance=s.account.remaining ∧ p.limit=bound x.security p.balance

theorem extract (x p) : point x=some p ↔ Valid x p := by
  cases a : current x with
  | error e => simp [Valid,point,a]
  | ok v =>
    obtain ⟨s,d⟩ := v
    cases m : d.effective with
    | none => simp [Valid,point,a,m]
    | some h =>
      cases b : x.record.agreement.decide x.record.facts h (through x) with
      | error e =>
        simp [point,a,m,guard,b,Valid,eq_comm (a:=h)]
        intro v
        simp [v,b]
      | ok z =>
        cases p with
        | mk t o j n l =>
          by_cases same : h=t
          · subst t
            simp [Valid,point,a,m,guard,b,connected,and_assoc]
            intro _ _ _
            constructor
            · rintro ⟨i,g,rfl,rfl,rfl,rfl⟩
              exact ⟨g,rfl,rfl,rfl⟩
            rintro ⟨g,rfl,rfl,rfl⟩
            exact ⟨j,g,rfl,rfl,rfl,rfl⟩
          simp [Valid,point,a,m,guard,b,same]

end Dogma.Assumption.Protection.Backup
