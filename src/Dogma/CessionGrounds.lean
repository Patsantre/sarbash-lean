import Dogma.CessionSource
import Dogma.CashObligation
set_option autoImplicit false
namespace Dogma.Cession

inductive Result where
  | undetermined
  | blocked (why : Gate)
  | noTrigger
  | noPortion
  | restricted
  | shifted (s : Share)
  deriving DecidableEq, Repr

def explain (r : Right) (e : Event) (t : Moment) (permit : Option Bool) : Result :=
  if inspect r e.move t != .pass then .blocked (inspect r e.move t)
  else if !certain e t then .undetermined
  else if !dueTo r e.move e.cause then .noTrigger
  else if count r e.cause = 0 then .noPortion
  else match permit with
    | none => .undetermined
    | some false => .restricted
    | some true => .shifted (splitAt r e.move (count r e.cause))

theorem explain_iff (r : Right) (e : Event) (t : Moment) (permit : Option Bool) (s : Share) :
    explain r e t permit = .shifted s ↔ permit = some true ∧ Change r e t true s := by
  rw [←change_iff];unfold explain change
  by_cases h : inspect r e.move t = .pass
  · cases hc : certain e t <;> cases hg : dueTo r e.move e.cause <;>
      by_cases k : count r e.cause = 0 <;> simp [h,k,hc,hg,Nat.pos_iff_ne_zero]
    cases permit with
    | none => simp
    | some b => cases b <;> simp
  · simp [h]

theorem before_evidence (r : Right) (e : Event) (t : Moment) (permit : Option Bool)
    (i : inspect r e.move t = .pass) (h : ¬∃ d, e.known = some d ∧
        e.move.date.through d = true ∧ d.through t = true) :
    explain r e t permit = .undetermined := by
  cases g : e.known <;> simp [g] at h <;> simp [explain,i,certain,g,Option.any]
  rename_i d
  cases k : e.move.date.through d <;> simp [k,h]

inductive Article where
  | notification385 | assignment388 | future388a | form389 | collection389a | warranty390
  deriving Repr, DecidableEq

inductive ExceptionSource where | code | act | nature
  deriving Repr, DecidableEq
structure Departure where
  target : Article
  reason : ExceptionSource
  substitute : Bool
  deriving DecidableEq, Repr
inductive Role where
  | beyond | general | omitted (byWhom : ExceptionSource) | replacement (byWhom : ExceptionSource)
  deriving DecidableEq, Repr

def borrowed (item : Article) (change : Option Departure) : Role :=
  if item == Article.notification385 then .beyond
  else match change with
    | none => .general
    | some x =>
      if x.target != item then .general
      else if x.substitute then .replacement x.reason else .omitted x.reason

theorem default_iff (item : Article) (change : Option Departure) :
    borrowed item change = .general ↔
      item ≠ .notification385 ∧ (∀ e, change = some e → e.target ≠ item) := by
  cases change with
  | none => by_cases h : item = .notification385 <;> simp [borrowed,h]
  | some e =>
    cases z : e.substitute <;> by_cases h : item = .notification385 <;>
      by_cases w : e.target = item <;> simp [borrowed,h,w,z] <;> simp_all

theorem special_iff (item : Article) (change : Option Departure) (src : ExceptionSource) :
    borrowed item change = .replacement src ↔
      item ≠ .notification385 ∧ change = some ⟨item,src,true⟩ := by
  cases change with
  | none => by_cases h : item = .notification385 <;> simp [borrowed,h]
  | some e =>
    obtain ⟨a,b,c⟩ := e
    cases c <;> by_cases h : item = .notification385 <;> by_cases w : a = item <;>
      simp [borrowed,h,w] <;> simp_all

namespace Archive
open Obligations.ClaimTransfer
open Obligations.ClaimTransfer.Statutory

def clock (t : Moment) : Obligations.Surety.Moment := ⟨t.day,t.pos⟩

theorem chronology (a b : Moment) :
    (clock a).before (clock b) = a.earlier b := by
  by_cases e : a.day = b.day <;> simp [clock,Obligations.Surety.Moment.before,Moment.earlier,e]

def whom : Kind → Character
  | .ordinary => .ordinary
  | .bodily => .lifeOrHealth
  | .maintenance => .maintenance
  | .otherInseparable => .otherInseparable

def claim (r : Right) : Claim Key Person Object :=
  ⟨r.b.key,r.b.debtor,r.b.creditor,r.b.object,r.b.units,Foreign.cashBond r.b,whom r.char⟩

def proposal (m : Move) (route : Route) : Proposal Key Person :=
  {id:=m.id,move:=⟨m.key,m.debtor,m.old,m.next,clock m.date⟩,route:=route}

theorem sameBan (r : Right) (m : Move) (t : Moment) (v : Route) (a : Terms) (z : Finding)
    (p : r.char ≠ .ordinary) (ok : (proposal m v).atTime (claim r) a (clock t) = .ok z) :
    z.passes = false ∧ ∀ e permitted, change r e t permitted = none := by
  have c : (claim r).character ≠ .ordinary := by
    cases h : r.char <;> simp_all [claim,whom]
  exact ⟨personalRightStays _ _ _ _ c _ ok,fun e permitted => fixed r e t permitted p⟩

theorem statutory_amount (r : Right) (f : Cession.Funding) (x : Receipt) (consent : Bool) :
    (statutoryScope (.amount x.attributed) .ordinary).divide r.b.units true consent =
      .ok ⟨count r (.expense f x),false⟩ := by
  rw [fundedAmount];simp [count,Nat.min_comm]

def onLoss (excluded intent same : Bool) :=
  (Statutory.Funding.insurance true same excluded intent).applies

theorem extra (excluded intent same : Bool) :
    onLoss excluded intent same = true ↔ same = true ∧ (excluded = false ∨ intent = true) := by
  simp [onLoss,Statutory.Funding.applies]

def insurance : Statutory.Basis Key := .performance (.insurance true true false false) 11

def rule (n : Nat) : Rule :=
  if n = 1 then .agreementForm else if n = 2 then .timeByContract
  else if n = 3 then .sellerWarranty else .turnOverCollections

def exceptionList (n : Nat) (b : Bool) : List (Statutory.Departure Key) :=
  if n = 0 then [] else [{rule:=rule n,source:=.otherStatute 9,hasReplacement:=b}]

def sheet (k n : Nat) (b : Bool) :=
  match insurance.application (rule k) (exceptionList n b) with
  | .ok .natureOfTransfer => 0
  | .ok .ordinary => 1
  | .ok (.excluded _) => 2
  | .ok (.special _) => 3
  | .error _ => 4

theorem focused :
    sheet 1 0 false = 0 ∧ sheet 2 0 false = 0 ∧ sheet 3 0 false = 0 ∧
    sheet 4 0 false = 1 ∧ sheet 4 2 true = 1 ∧ sheet 4 4 true = 3 ∧
    sheet 4 4 false = 2 ∧
    borrowed .notification385 none = .beyond ∧
    insurance.application .registration [] = .ok .ordinary := by
  repeat' first | apply And.intro | rfl

end Archive
end Dogma.Cession
