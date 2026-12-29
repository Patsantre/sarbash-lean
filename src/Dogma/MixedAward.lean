import Dogma.Mixed
import Dogma.Quotation
set_option autoImplicit false
namespace Dogma.Redress.Shared



def apportioned (s : Scale) (base : Nat) : Option Nat := do
  let n ← s.exact base
  if 0<n ∧ n<base then some (base-n) else none
theorem share (s b l) : apportioned s b=some l ↔
    ∃ n, 0<s.denominator ∧ n*s.denominator=b*s.numerator ∧ 0<n ∧ n<b ∧ n+l=b := by
  simp only [apportioned,bind,Option.bind_eq_some,Scale.exact_iff]
  apply exists_congr
  intro n
  split
  · simp; constructor <;> intro h <;> simp_all <;> omega
  · simp; omega

def avoid (reasonable skipped : Bool) (actual earlier : Nat) :=
  if reasonable && skipped then actual-earlier else 0
theorem cost (a b n r s) (p : 0<n) : avoid r s a b=n ↔ r=true ∧ s=true ∧ b+n=a := by
  cases r <;> cases s <;> simp [avoid] <;> omega

structure Case where
  file : Fault.File
  loss : Loss
  facts : Facts
  growth : Evidence
  omission : Evidence
  contribution : Episodes
  prior : Nat
  paid : Nat
  deriving DecidableEq, Repr
def judgment (v : Policy) (a : Case) (t : Moment) (d : Decision) : Option Outcome := do
  if !(d.known.through t) then return Outcome.awaiting
  if !(a.file.breach.event.through d.known && a.loss.atTime.through d.known) then
    return Outcome.inconsistent
  let b ← Fault.award .business .text a.file d.known a.loss
  if a.contribution.fits a.facts a.growth a.omission then
    let risk := Fault.standard .business a.file.facts a.file.breach.event==Fault.Standard.risk
    some (assess (splitPower v risk a.facts a.contribution) b.units a.prior a.paid t d)
  else none

theorem decision (v a t d z) :
    judgment v a t d=some (.decided z) ↔
    d.known.through t=true ∧ a.file.breach.event.through d.known=true ∧
    a.loss.atTime.through d.known=true ∧
    ∃ b, Fault.award .business .text a.file d.known a.loss=some b ∧ a.contribution.fits a.facts a.growth a.omission=true ∧
      d.amount=b.units ∧
      Valid (splitPower v (Fault.standard .business a.file.facts a.file.breach.event==Fault.Standard.risk)
        a.facts a.contribution) b.units a.prior d.left ∧ account b.units a.prior d.left a.paid=z := by
  cases now : d.known.through t <;> cases happened : a.file.breach.event.through d.known <;>
    cases suffered : a.loss.atTime.through d.known <;>
    simp [judgment,now,happened,suffered]
  cases h : a.contribution.fits a.facts a.growth a.omission <;>
    simp [bind,Option.bind_eq_some,h,assessment,now]

namespace Trials
open Fault.Trials (file yes no day harm)
def context : Policy := ⟨.objective,.corresponding⟩
def broad : Policy := ⟨.objective,.permissive⟩
def faultOnly : Policy := ⟨.fault,.corresponding⟩
def theft : Facts := ⟨true,true,.yes,false,false,false,false,true⟩
def omitted : Facts := ⟨true,false,.unknown,false,true,true,true,false⟩
def increased : Facts := ⟨true,false,.yes,true,false,false,false,false⟩

def base (business careful : Bool) (paid : Nat) : Case :=
  let x := if careful then yes else no
  ⟨file business x x 6,{harm with units:=100},theft,.no,.no,⟨true,false,false⟩,0,paid⟩

def review (prior left why seen : Nat) :=
  let m := power context false (if why==1 then theft else omitted) true
  let k := if m==.must then 1 else 2
  match assess m 100 prior 0 (day seen) ⟨100,left,day 5⟩ with
  | .finer => [k,3,0,0]
  | .awaiting => [k,1,0,0] | .inconsistent => [k,2,0,0]
  | .decided r => [k,0,r.further,r.unpaid]
def net (biz careful left paid : Nat) :=
  match judgment context (base (biz==1) (careful==1) paid) (day 7) ⟨100,left,day 7⟩ with
  | some .inconsistent => [1,0,0,0]
  | some (.decided z) => [0,z.further,z.unpaid,(decide (z.unpaid>0)).toNat]
  | _ => [0,0,0,0]

theorem warehouse :
    power context false theft true=.must ∧
    power context false {theft with creditorCaused:=false} true=.neither ∧
    power context false {theft with debtorCaused:=false} true=.neither ∧
    apportioned ⟨1,4⟩ 8=some 6 ∧ apportioned ⟨1,2⟩ 8=some 4 ∧
    apportioned ⟨1,3⟩ 8=none ∧
    6 ∈ possible context false theft 8 0 ∧ 4 ∈ possible context false theft 8 0 ∧
    8 ∉ possible context false theft 8 0 ∧
    8 ∈ possible broad true theft 8 0 ∧ 8 ∉ possible context true theft 8 0 ∧
    power context true increased true=.may ∧ power broad true increased true=.may ∧
    power context false increased false=.neither := by decide

theorem mitigation :
    options context false omitted=[.may,.may] ∧ options faultOnly false omitted=[.neither,.may] ∧
    options faultOnly false {omitted with blame:=.yes}=[.may] ∧
    power context false {omitted with couldPrevent:=false} false=.neither ∧
    power context false {omitted with priorDuty:=true} false=.may ∧
    avoid true true 150 125=25 ∧ avoid false true 150 125=0 ∧
    accepts .may 50 0 25=true ∧ accepts .may 50 0 50=true ∧
    review 40 60 1 7=[1,0,0,60] ∧ review 41 60 1 7=[1,2,0,0] ∧
    review 20 60 1 4=[1,1,0,0] ∧ review 20 60 1 7=[1,0,20,60] ∧
    review 0 100 1 7=[1,2,0,0] ∧ review 0 100 2 7=[2,0,0,100] ∧
    net 1 1 70 10=[0,30,60,1] ∧ net 0 1 70 10=[0,0,0,0] ∧
    net 1 1 100 10=[1,0,0,0] ∧
    judgment broad (base true true 10) (day 7) ⟨100,100,day 6⟩=some (.decided ⟨0,90,0⟩) ∧
    judgment context (base true true 70) (day 7) ⟨100,50,day 6⟩=some (.decided ⟨50,0,20⟩) := by
  repeat' first | apply And.intro | rfl
theorem sequence :
    let ask := fun d t => judgment context (base true true 10) (day t) ⟨100,70,day d⟩
    ask 3 7=some .inconsistent ∧ ask 5 7=none ∧ ask 6 5=some .awaiting ∧
    ask 6 7=some (.decided ⟨30,60,0⟩) ∧
    judgment context {base true true 10 with loss:={harm with units:=100,atTime:=day 7}}
      (day 7) ⟨100,70,day 6⟩=some .inconsistent := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Shared
