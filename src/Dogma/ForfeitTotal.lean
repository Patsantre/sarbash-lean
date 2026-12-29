import Dogma.ForfeitCredit
set_option autoImplicit false
set_option maxRecDepth 14000
namespace Dogma.Forfeit.Court.Total
open Obligations.Penalty (DamagesRule)
theorem change (full reduced loss : Nat) (h : reduced<full) :
    (loss-full<loss-reduced ↔ reduced<loss) ∧
    (loss-reduced=loss-full ↔ loss≤reduced) ∧
    (loss-reduced)-(loss-full)=min full loss-min reduced loss := by omega

inductive Excess where | common | designated deriving Repr, DecidableEq
structure Sum where
  award : Nat
  more : Nat
  leftFee : Nat
  leftHarm : Nat
  excess : Nat
  deriving Repr, DecidableEq
def Sum.total (s : Sum) := s.award+s.more
def Sum.rest (s : Sum) := s.leftFee+s.leftHarm

def split (v : Excess) (rule : DamagesRule) (fee damage pf pd : Nat) :=
  let z := rule.split fee damage
  let p := z.penalty
  let d := z.damages
  if v==Excess.common && rule==DamagesRule.offset then
    Sum.mk p d (p-pf-(pd-d)) (d-pd-(pf-p)) ((pf+pd)-(p+d))
  else Sum.mk p d (p-pf) (d-pd) ((pf-p)+(pd-d))

theorem full (p d x y) :
    let s := split .common .offset p d x y
    s.total=max p d ∧ s.rest=max p d-(x+y) ∧
    s.total+s.excess=s.rest+(x+y) ∧ (s.rest=0 ∨ s.excess=0) := by
  simp [split,Sum.total,Sum.rest]
  omega

theorem apart (v r p d x y) :
    let s := split v r p d x y
    s.total+s.excess=s.rest+(x+y) := by
  cases r <;> cases v <;> simp [split,Sum.total,Sum.rest] <;> omega

theorem matchPrevious (r : DamagesRule) (p d x y : Nat) :
    let s := split .common r p d x y
    let z := r.split p d
    s.leftFee=r.remaining z.penalty x z.damages y ∧
    s.leftHarm=r.remaining z.damages y z.penalty x := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem gap (p d x y) :
    (split .common .offset p d x y).rest < (split .designated .offset p d x y).rest ↔
      (p<x ∧ y<d-p) ∨ (d-p<y ∧ x<p) := by
  simp [split,Sum.rest]
  omega

structure Pair where
  charge : Bond
  loss : Bond
  since : Moment
  feeEvent : Key
  harmEvent : Key
  deriving Repr, DecidableEq

def same (a : Pair) :=
  let p := a.charge
  let d := a.loss
  p.key != d.key && p.source==d.source && p.key != p.source && d.key != d.source &&
  a.feeEvent==a.harmEvent && p.deal==d.deal &&
  p.debtor==d.debtor && p.creditor==d.creditor && p.object==d.object &&
  Foreign.money p.object && p.conduct==Mode.doAct && d.conduct==Mode.doAct

theorem separate (a e) (h : same a=true) :
    ¬ (Qualifies a.charge e ∧ Qualifies a.loss e) := by
  rintro ⟨p,q⟩
  have z : a.charge.key≠a.loss.key := by
    simp [same,and_assoc] at h; exact h.1
  exact z (p.2.1.symm.trans q.2.1)

def pay (v r) (a : Pair) (t : Moment) (xs : List (Item Delivery)) :=
  let after := xs.filter fun e => a.since.earlier e.time
  if same a && a.since.through t && Trace.ordered xs then
    some (split v r a.charge.units a.loss.units (volume a.charge t after) (volume a.loss t after))
  else none

theorem pay_iff (v r a t xs z) : pay v r a t xs=some z ↔
    same a=true ∧ a.since.through t=true ∧ Trace.Admissible xs ∧
    ∃ x y, Received a.charge t (xs.filter fun e => a.since.earlier e.time) x ∧
      Received a.loss t (xs.filter fun e => a.since.earlier e.time) y ∧
      split v r a.charge.units a.loss.units x y=z := by
  simp [pay,Trace.ordered_iff,← received_iff,and_assoc]

namespace Trials
open Redress.Fault.Trials (day)
open Court.Trials (file caseOf)
def row (loss motion paid extra : Nat) :=
  let e := file (motion==1) true true true
  let n := (Obligations.Penalty.Tariff.mk 0 100 none).scaledAt 3000 / 10000
  let m := caseOf .contract true n
  let award := if power text m e then n/2 else n
  let r := if extra==1 then DamagesRule.cumulative else DamagesRule.offset
  let s := split .common r award loss paid 0
  if accepted text .preserve m e award then [s.award,s.more,s.total,s.rest] else []

def pair : Pair :=
  ⟨Forfeit.debt Forfeit.Trials.title 8 15,Forfeit.debt Forfeit.Trials.title 9 40,day 4,16,16⟩
def payIn (u k p x : Nat) : Item Delivery := ⟨u,4,⟨5,u⟩,⟨k,2,p,.money 1,x⟩⟩
def remit (v a es) := pay v .offset a (day 6) es
def z := payIn 11 8 3 20

theorem amounts :
    row 40 0 0 0=[30,10,40,40] ∧ row 40 1 0 0=[15,25,40,40] ∧
    row 10 0 0 0=[30,0,30,30] ∧ row 10 1 0 0=[15,0,15,15] ∧
    row 15 1 0 0=[15,0,15,15] ∧ row 40 1 45 1=[15,40,55,40] ∧
    row 40 1 20 0=[15,25,40,20] ∧ row 40 1 45 0=[15,25,40,0] ∧
    (split .common .offset 70 90 0 0).more=20 ∧
    (split .common .offset 100 90 0 0).more=0 ∧
    remit .common pair [z]=some ⟨15,25,0,20,0⟩ ∧
    remit .designated pair [z]=some ⟨15,25,0,25,5⟩ ∧
    remit .common pair [z,payIn 12 9 3 20]=some ⟨15,25,0,0,0⟩ ∧
    remit .common pair [z,payIn 12 9 4 20]=some ⟨15,25,0,20,0⟩ ∧
    remit .common pair [z,z]=none ∧
    remit .common {pair with harmEvent:=17} [z]=none ∧
    remit .common {pair with loss:={pair.loss with key:=8}} [z]=none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Forfeit.Court.Total
