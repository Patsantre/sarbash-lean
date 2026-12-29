import Dogma.MeansExamples
import Dogma.OffsetVeto
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Secondary.Means.Instant
open Offset




structure Facts where
  principal : Claim
  opposite : Claim
  birth : Moment
  otherBirth : Moment
  right : Evidence := .yes
  otherRight : Evidence := .yes
  canPrepay : Bool := false
  protested : Bool := false
  reasonable : Bool := false
  barred : Bool := false
  ban : Veto.Issue := ⟨.no,.no,{},.other,.other⟩
  deriving Repr, DecidableEq

structure World where
  owns : Bool
  counter : Bool
  law : Bool
  terms : Bool
  deriving Repr, DecidableEq

def worlds (d : Facts) :=
  d.right.options.bind fun a => d.otherRight.options.bind fun b =>
    (Veto.worlds d.ban).map fun v => World.mk a b v.1 v.2

def Fits (d : Facts) (w : World) :=
  d.right.allows w.owns=true ∧ d.otherRight.allows w.counter=true ∧
  d.ban.law.allows w.law=true ∧ d.ban.contract.allows w.terms=true

theorem worlds_iff (d : Facts) (w : World) : w ∈ worlds d ↔ Fits d w := by
  simp only [worlds,Fits,Joint.collect,Evidence.option_iff,List.mem_map]
  constructor
  · rintro ⟨a,ha,b,hb,⟨l,c⟩,h,rfl⟩
    exact ⟨ha,hb,(Veto.worlds_iff ..).mp h⟩
  · rintro ⟨ha,hb,k⟩
    exact ⟨_,ha,_,hb,(w.law,w.terms),(Veto.worlds_iff ..).mpr k,rfl⟩

structure Rule where
  hearing : Hearing.Policy := {}
  guard : Veto.Social := .either
  deriving Repr, DecidableEq

def probe (d : Facts) (t : Moment) (n : Nat) (w : World) : Hearing.File :=
  let a := d.principal.b
  let b := d.opposite.b
  {d:=⟨d.opposite,d.principal,⟨0,b.deal,t,⟨a.creditor,b.creditor,a.key,b.key,n,some t⟩⟩,none⟩,
   bornActive:=d.birth,bornPassive:=d.otherBirth,
   canPrepay:=d.canPrepay,protested:=d.protested,reasonable:=d.reasonable,
   availableRight:=Evidence.ofOption (some (w.owns && w.counter)),prohibited:=d.barred}

def trial (p : Rule) (d : Facts) (t : Moment) (n : Nat) (w : World) :=
  Veto.qualify p.guard d.ban (probe d t n w) (w.law,w.terms)

def targets (d : Facts) :=
  let a := d.principal.b
  let b := d.opposite.b
  let s := d.ban.scope
  (s.byParty.isNone || s.byParty==some a.creditor) &&
  (s.onClaim.isNone || s.onClaim==some a.key || s.onClaim==some b.key)

def openAt (p : Rule) (d : Facts) (t : Moment) (w : World) :=
  Hearing.threshold p.hearing (probe d t 1 w) t (w.owns && w.counter) &&
  !w.law && !Veto.guards p.guard d.ban.first d.ban.second

def total (d : Facts) (s : Register.Ledger) :=
  min (Register.room s d.opposite) (Register.room s d.principal)

def ceiling (p : Rule) (d : Facts) (t : Moment) (s : Register.Ledger) (w : World) :=
  if openAt p d t w then
    if w.terms && targets d then min (total d s) d.ban.scope.above else total d s
  else 0

theorem positive (p : Rule) (d : Facts) (t : Moment) (w : World)
    (n : Nat) (h : 0<n) :
    Hearing.threshold p.hearing (probe d t n w) t (w.owns && w.counter) =
    Hearing.threshold p.hearing (probe d t 1 w) t (w.owns && w.counter) := by
  cases v : p.hearing.mature <;>
    simp only [Hearing.threshold,Hearing.point,probe,identified,address,Option.any,
      Hearing.adjusted,v,operative,available,decide_eq_true h] <;> rfl

theorem test (p : Rule) (d : Facts) (t : Moment) (w : World)
    (n : Nat) (h : 0<n) :
    Hearing.verdict p.hearing (trial p d t n w) t = .yes ↔
    openAt p d t w=true ∧ (w.terms=true → targets d=true → n ≤ d.ban.scope.above) := by
  have base : Hearing.verdict p.hearing (trial p d t n w) t = .yes ↔
      Hearing.threshold p.hearing (probe d t n w) t (w.owns && w.counter)=true ∧
      Veto.reject p.guard d.ban (probe d t n w).d.notice.what (w.law,w.terms)=false := by
    have det (f : Hearing.File) (r : Bool) (k : f.availableRight=Evidence.ofOption (some r)) :
        Hearing.verdict p.hearing f t = .yes ↔ Hearing.threshold p.hearing f t r=true := by
      unfold Hearing.verdict
      have one : f.availableRight.options=[r] := by rw [k];cases r <;> decide
      rw [one]
      unfold Evidence.conclude
      simp only [List.any_cons,List.any_nil,Bool.or_false]
      cases Hearing.threshold p.hearing f t r <;> decide
    rw [det (trial p d t n w) (w.owns && w.counter) rfl]
    cases g : Veto.reject p.guard d.ban (probe d t n w).d.notice.what (w.law,w.terms)
    · simp [trial,Veto.qualify,g]
    · simp [trial,Veto.qualify,g,Hearing.threshold]
  have cover : Veto.covers d.ban.scope (probe d t n w).d.notice.what =
      (targets d && decide (d.ban.scope.above < n)) := rfl
  rw [base,positive p d t w n h]
  unfold openAt Veto.reject
  dsimp only
  rw [cover]
  cases w.terms <;> cases targets d <;> simp [and_assoc,and_comm,and_left_comm]
end Dogma.Secondary.Means.Instant
