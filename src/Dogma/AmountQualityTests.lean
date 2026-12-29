import Dogma.AmountQualityRefusal
import Dogma.SurplusMoneyTests


set_option autoImplicit false

namespace Dogma.AmountQuality
open Redress Redress.Release Redress.Release.Later Redress.Release.Later.Extra
open Redress.Release.Later.Extra.Quantity
open Redress.Release.Later.Extra.Quantity.Separate (Version)
open CommonReading

namespace Tests
open Extra.Trials
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

def instruction (p a : Evidence) : Instruction :=
  {Quantity.Tests.specific with clause := signed p, onAccount := a}

def initial : Input :=
  ⟨Quantity.Tests.both,table,instruction .no .unknown,Separate.Examples.pending,Trials.close⟩

def poor := quality initial true
def observed (r a : Evidence) : Input :=
  {poor with f := hand 1 2 true r, u := instruction .no a}

def projection (x : Input) (w : Accepted.View) :=
  (run x w).map fun z =>
    (z.1.receipt,z.1.account,z.2.initial.units,money z.2,z.2.current.units)

theorem gap :
    Domain poor ∧ BothPaid poor.s poor.f poor.t ∧
    poor.f = {initial.f with faulty := true} ∧
    Separate.effect poor.ss poor.s poor.u poor.f poor.t = .empty ∧
    Quantity.run poor.ss .acceptance poor.s poor.u poor.f poor.t = [] ∧
    released .both .distinct (JointAnswer.accountFile ⟨.usual,.no,3,7⟩ poor.f)
      poor.t (wires poor.f poor.t) = .no ∧
    cash poor = .one (true,false) ∧
    (views poor).length = 4 ∧ aligned poor = [version false,version true] := by
  have d : Domain poor := (check_iff ..).mp rfl
  have paid : BothPaid poor.s poor.f poor.t := (both_iff ..).mp rfl
  have pre := old_gap d rfl rfl .acceptance
  have p := (views_iff poor (version true)).mp (by
    rw [(choices d rfl rfl rfl).1]
    simp [version])
  exact ⟨d,paid,rfl,pre.1,pre.2,(ordinary_no p rfl 3 7).1,rfl,rfl,rfl⟩

theorem singleChange :
    cash initial = cash poor ∧
    remaining initial .qualitySurvives = .differs ∧
    remaining poor .qualitySurvives = .one 1 ∧
    remaining poor .acceptance = .differs ∧ remaining poor .quotation = .missing ∧
    projection initial .qualitySurvives =
      [(false,false,some 1,(true,false),some 1),(true,true,some 0,(true,false),some 0)] ∧
    projection poor .acceptance =
      [(false,false,some 1,(true,false),some 1),(true,true,some 0,(true,false),some 0)] ∧
    projection poor .qualitySurvives =
      [(false,false,some 1,(true,false),some 1),(true,true,none,(true,false),some 1)] := by
  repeat' first | apply And.intro | rfl

def evidence (b : Bool) := Evidence.ofOption (some b)

theorem matrix (r a : Bool) :
    let x := observed (evidence r) (evidence a)
    cash x = .one (true,false) ∧
    remaining x .acceptance = (if r = a then .one (if r then 0 else 1) else .empty) ∧
    remaining x .qualitySurvives = (if r = a then .one 1 else .empty) ∧
    remaining x .quotation = (if r = a then .missing else .empty) ∧
    (Quantity.run x.ss .qualitySurvives x.s x.u x.f x.t).map (fun y => y.2.current.units) =
      (if r = a then [some 1] else []) := by
  cases r <;> cases a <;> repeat' first | apply And.intro | rfl

def special (b : Evidence) : Input :=
  {poor with u := {extension with clause := signed b,onAccount := .unknown}}

def untilDecision (x : Input) :=
  {x with u := {x.u with clause := {x.u.clause with payUntil := .decision}}}

def limited (x : Input) :=
  {x with u := {x.u with clause := {x.u.clause with qualityAt := .decision}}}

def last (w : Wire) : Input :=
  {special .yes with f := {poor.f with awards := [damages,w]}}

theorem exceptions :
    cash {initial with u := instruction .yes .unknown} = .one (true,true) ∧
    cash {poor with u := instruction .yes .unknown} = .one (true,false) ∧
    cash (special .yes) = .one (true,true) ∧
    remaining (special .yes) .quotation = .one 0 ∧
    remaining (special .yes) .qualitySurvives = .one 0 ∧
    low (special .yes) ⟨true,true,false,false⟩ 3 7 = .yes ∧
    cash (untilDecision (special .yes)) = .one (true,false) ∧
    low (untilDecision (special .yes)) ⟨true,true,false,false⟩ 3 7 = .no ∧
    remaining (limited poor) .qualitySurvives = .missing ∧
    remaining {poor with t := ⟨2,0⟩} .qualitySurvives = .missing ∧
    cash (last {penalty with what := {penalty.what with paid := 2}}) = .one (false,false) ∧
    cash (last {penalty with deal := 56}) = .one (false,false) ∧
    cash (last {penalty with uid := damages.uid}) = .empty ∧
    cash {special .yes with u := {extension with
      onAccount := .unknown
      clause := {extension.clause with mode := .election .creditor (some {paper with event := 202})}}} = .one (true,false) := by
  repeat' first | apply And.intro | rfl



theorem attack :
    let x := special .unknown
    cash x = .differs ∧ remaining x .qualitySurvives = .differs ∧
    (∃ v a, (v,a) ∈ run x .qualitySurvives ∧ money a = (true,true)) ∧
    (∃ v a, (v,a) ∈ run x .qualitySurvives ∧ a.current.units = some 1) ∧
    ¬∃ v a, (v,a) ∈ run x .qualitySurvives ∧
      money a = (true,true) ∧ a.current.units = some 1 := by
  let x := special .unknown
  have row (b : Bool) : (⟨b,b,false,false⟩,record x .qualitySurvives ⟨b,b,false,false⟩) ∈
      run x .qualitySurvives := by
    apply (generated ..).mpr
    refine ⟨(aligned_iff ..).mp ?_,rfl⟩
    cases b <;> decide
  refine ⟨rfl,rfl,⟨_,_,row true,rfl⟩,⟨_,_,row false,rfl⟩,?_⟩
  rintro ⟨v,a,m,e,n⟩
  have k := balance_iff ((run_iff ..).mp m)
  have pos := k.1.mp (congrArg Prod.snd e)
  have zero := k.2.1.mpr (.inr pos)
  rw [n] at zero
  contradiction

theorem boundaries :
    cash (observed .yes .no) = .one (true,false) ∧
    run (observed .yes .no) .acceptance = [] ∧
    cash (observed .conflict .unknown) = .empty ∧
    cash (observed .unknown .conflict) = .empty ∧
    cash (special .conflict) = .empty ∧
    cash {poor with ss := poor.ss ++ Separate.Examples.lower} = .empty ∧
    cash {poor with f := hand 1 1 true .unknown} = .empty ∧
    cash {poor with f := {poor.f with goods := {poor.f.goods with place := 9}}} = .empty ∧
    cash {poor with f := {poor.f with otherGround := true}} = .empty ∧
    cash {poor with t := ⟨1,0⟩} = .empty ∧
    redelivery .compensationOnly poor.f = false := by
  repeat' first | apply And.intro | rfl

def payment (n : Nat) : Item Delivery := ⟨210,55,⟨2,1⟩,⟨71,19,11,.money 1,n⟩⟩
def price (n : Nat) : Price := { key := 71, rate := 10, payments := [payment n] }

def objections (x : Input) (w : Accepted.View) (p : Price) :=
  (study x w p).map fun z => (z.2.1.current.units,z.2.2)

theorem separateObjection :
    objections poor .qualitySurvives (price 9) =
      [(some 1,.objection),(some 1,.objection)] ∧
    objections poor .qualitySurvives (price 10) =
      [(some 1,.passes),(some 1,.passes)] ∧
    objections poor .acceptance (price 9) =
      [(some 1,.objection),(some 0,.exhausted)] ∧
    objections poor .quotation (price 9) = [(none,.unknownDebt),(none,.unknownDebt)] ∧
    objections poor .qualitySurvives {price 9 with rules := {agreed := some true}} =
      [(some 1,.passes),(some 1,.passes)] ∧
    objections poor .qualitySurvives {price 9 with rules := {agreed := some true,special := some false}} =
      [(some 1,.objection),(some 1,.objection)] ∧
    objections poor .qualitySurvives {price 10 with payments := [{payment 10 with uid := 203}]} =
      [(some 1,.unknownPrice),(some 1,.unknownPrice)] := by
  repeat' first | apply And.intro | rfl

def pairings (x : Input) := (compareReadings x).map fun z =>
  (z.1.receipt,money z.2.1,z.2.1.current.units,z.2.2.current.units)

theorem readings :
    pairings initial = [(false,(true,false),some 1,some 1),(true,(true,false),some 0,some 0)] ∧
    pairings poor = [(false,(true,false),some 1,some 1),(true,(true,false),some 0,some 1)] ∧
    resolve poor (version false) = observed .no .no ∧
    resolve poor (version true) = observed .yes .yes := by
  repeat' first | apply And.intro | rfl


theorem oneHistory (b : Bool) (w : Accepted.View) :
    let v := version b
    let a := record poor w v
    let y := resolve poor v
    (v,a) ∈ run poor w ∧ (v.pact,a) ∈ Quantity.run y.ss w y.s y.u y.f y.t ∧
    money a = (true,false) ∧ low poor v 3 7 = .no := by
  let v := version b
  have m : (v,record poor w v) ∈ run poor w := by
    refine (generated ..).mpr ⟨(aligned_iff ..).mp ?_,rfl⟩
    rw [gap.2.2.2.2.2.2.2.2]
    cases b <;> simp [v]
  exact ⟨m,((replay_iff ..).mp m).2,rfl,rfl⟩


theorem timing :
    let o := {poor.f.order with due := poor.t}
    let ss : Signatures := [(11,⟨o,true⟩),(19,⟨o,true⟩)]
    let atDue := {poor with ss := ss, f := {poor.f with order := o}}
    objections atDue .qualitySurvives (price 9) = [(some 1,.early),(some 1,.early)] ∧
    objections {atDue with t := ⟨3,1⟩} .qualitySurvives (price 9) =
      [(some 1,.objection),(some 1,.objection)] ∧
    objections poor .qualitySurvives {price 10 with payments := [{payment 10 with deal := 56}]} =
      [(some 1,.unknownPrice),(some 1,.unknownPrice)] := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.AmountQuality
