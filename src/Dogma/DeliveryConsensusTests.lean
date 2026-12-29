import Dogma.DeliveryConsensusBridge
import Dogma.PlaceReleaseTests
set_option autoImplicit false

namespace Dogma.DeliveryConsensus
open Redress Redress.Release Redress.Release.Later Redress.Release.Later.Extra
open Redress.Release.Later.Extra.Quantity
open Redress.Release.Later.Extra.Quantity.Separate (Version)
open AmountQuality (Input money ByReceipt)
open CommonReading

namespace Tests
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000



def order : Quality.Order :=
  ⟨⟨41,51,61,.agreement,2,1,.doAct,.thing 15,1⟩,⟨7,1⟩,[⟨.term,7⟩]⟩

def lossWire : Wire := ⟨303,51,⟨7,3⟩,⟨.damages,41,2,1,3,3⟩⟩
def fineWire : Wire := ⟨305,51,⟨7,5⟩,⟨.penalty,41,2,1,2,2⟩⟩
def paper : Declaration := ⟨1,51,41,301,302,⟨7,2⟩,.value⟩
def clause : Clause :=
  { pact := ⟨.no,51,41,[⟨false,false,true⟩],2,3⟩
    mode := .election .creditor (some paper)
    reach := .entire }

def seven : Input :=
  ⟨[(2,⟨order,true⟩),(1,⟨order,true⟩)],two ⟨.usual,.no,2,3⟩,
    ⟨clause,[⟨false,false,true⟩],.unknown⟩,
    ⟨order,⟨⟨301,51,⟨7,1⟩,⟨41,2,1,.thing 15,2⟩⟩,7,true⟩,true,
      ⟨302,51,⟨7,2⟩,⟨1,41,301,.unknown⟩⟩,[lossWire,fineWire],false⟩,⟨7,5⟩⟩

def eight : Input := {seven with f := {seven.f with goods := {seven.f.goods with place := 8}}}

def brief (x : Input) := (report x).cases.map fun k =>
  (k.version,k.quotation.current.units,k.acceptance.current.units,k.quality.initial.units,
    money k.quality,k.quality.current.units)

def result (x : Input) :=
  ((report x).commonCash,(report x).quotation,(report x).acceptance,(report x).quality)

theorem breach33 :
    AmountQuality.remaining seven .qualitySurvives = .one 1 ∧
    AmountQuality.remaining eight .qualitySurvives = .empty ∧
    Quantity.run eight.ss .qualitySurvives eight.s eight.u eight.f eight.t = [] ∧
    (report seven).inspection = ⟨true,false,true,.yes,true⟩ ∧
    (report eight).inspection = ⟨true,false,true,.no,true⟩ ∧
    (report eight).order.claim.object = .thing 15 ∧ (report eight).goods.place = 8 ∧
    (report eight).faulty = true ∧ (report eight).extra = 1 ∧
    (views eight) = [⟨false,false,false,false⟩,⟨false,false,false,true⟩,
      ⟨false,false,true,false⟩,⟨false,false,true,true⟩] ∧
    aligned eight = [AmountQuality.version false,AmountQuality.version true] ∧
    brief eight = [(AmountQuality.version false,none,some 1,some 1,(true,false),some 1),
                   (AmountQuality.version true,none,some 0,none,(true,false),some 1)] ∧
    result eight = (.one (true,false),.missing,.differs,.one 1) ∧
    (report eight).lines =
      [⟨⟨0,.penalty,2⟩,⟨0,2,0⟩,2,⟨2,0,0⟩⟩,⟨⟨1,.damages,3⟩,⟨0,3,0⟩,3,⟨3,0,0⟩⟩] := by
  repeat' first | apply And.intro | rfl

theorem witnesses (w : Accepted.View) (r : Bool) :
    let v := AmountQuality.version r
    let a := record eight w v
    (v,a) ∈ run eight w ∧ (false,a) ∈ replay eight w v ∧
    (AmountQuality.resolve eight v).f.goods = eight.f.goods ∧
    (AmountQuality.resolve eight v).f.awards = eight.f.awards := by
  intro v a
  have m : (v,a) ∈ run eight w := by
    apply (generated ..).mpr
    refine ⟨(aligned_iff ..).mp ?_,rfl⟩
    cases r <;> decide
  exact ⟨m,((replay_iff (x := eight) (by decide)
    ((PlaceRelease.place_no_iff ..).mp rfl) w v a).mp m).2,rfl,rfl⟩

def decided (x : Input) (r a : Evidence) : Input :=
  let d := x.f.decision
  {x with
    f := {x.f with decision := {d with what := {d.what with finalReceipt := r}}},
    u := {x.u with onAccount := a}}

def active (p : Evidence) : Input :=
  {eight with u :=
    ⟨{clause with pact := {clause.pact with existsForParties := p}},[⟨true,false,true⟩],.unknown⟩}

def certain (b : Bool) := Evidence.ofOption (some b)

theorem matrix (r a b : Bool) :
    let x := decided (active (certain b)) (certain r) (certain a)
    views x = [⟨b,b,r,a⟩] ∧
    cash x = .one (true,b) ∧
    remaining x .qualitySurvives = (if r = a then .one (if b then 0 else 1) else .empty) ∧
    remaining x .acceptance = (if r = a then .one (if b || r then 0 else 1) else .empty) ∧
    remaining x .quotation = (if r = a then (if b then .one 0 else .missing) else .empty) := by
  cases r <;> cases a <;> cases b <;> repeat' first | apply And.intro | rfl

theorem dissent :
    result (decided eight .yes .no) = (.one (true,false),.empty,.empty,.empty) ∧
    result (decided eight .conflict .unknown) = (.empty,.empty,.empty,.empty) ∧
    result (AmountQuality.quality eight false) = (.one (true,false),.missing,.differs,.differs) ∧
    result {eight with t := ⟨7,4⟩} = (.one (false,false),.missing,.differs,.missing) ∧
    result {eight with u := {eight.u with clause := {clause with qualityAt := .decision}}} =
      (.one (true,false),.missing,.differs,.missing) ∧
    result (active .unknown) = (.differs,.missing,.differs,.differs) ∧
    result (active .yes) = (.one (true,true),.one 0,.one 0,.one 0) := by
  repeat' first | apply And.intro | rfl



def withFine (e : Wire) : Input :=
  {active .yes with f := {eight.f with awards := [lossWire,e]}}

def partly := withFine {fineWire with what := {fineWire.what with paid := 1}}

theorem latePayment :
    result partly = (.one (false,false),.missing,.differs,.missing) ∧
    (report partly).lines.map (fun l => (l.initial.openAmount,l.added,l.current.openAmount)) =
      [(2,1,1),(3,3,0)] ∧
    ((report partly).cases.map fun k => k.quality.current.units) = [some 1,none] ∧
    ((report (withFine fineWire)).cases.map fun k =>
      (k.acceptance.initial.units,k.acceptance.current.units,k.acceptance.newRelease)) =
      [(some 1,some 0,true),(some 0,some 0,false)] ∧
    cash (withFine {fineWire with what := {fineWire.what with debt := 42}}) =
      .one (false,false) ∧
    cash (withFine {fineWire with time := ⟨7,6⟩}) = .one (false,false) ∧
    cash (withFine {fineWire with uid := 303}) = .empty ∧
    cash (withFine {fineWire with what := {fineWire.what with fullAmount := 1}}) = .empty := by
  repeat' first | apply And.intro | rfl

def changeClause (c : Clause) : Input := {active .yes with u := {(active .yes).u with clause := c}}

theorem scopeChanges :
    let x := active .yes
    let c := x.u.clause
    let ordinary : Verdict (Bool × Bool) × Verdict Nat × Verdict Nat × Verdict Nat :=
      (.one (true,false),.missing,.differs,.one 1)
    result {x with u := {x.u with surplus := [⟨false,false,true⟩]}} = ordinary ∧
    result {x with u := {x.u with surplus := [⟨true,false,false⟩]}} = ordinary ∧
    result {x with f := seven.f} = ordinary ∧
    result (changeClause {c with pact := {c.pact with debt := 42}}) = ordinary ∧
    result (changeClause {c with mode := .election .creditor (some {paper with event := 302})}) =
      ordinary ∧
    result (changeClause {c with payUntil := .decision}) = ordinary ∧
    result (active .conflict) = (.empty,.empty,.empty,.empty) := by
  repeat' first | apply And.intro | rfl


theorem attack :
    let x := active .unknown
    (report x).payments.length = 8 ∧ (report x).cases.length = 4 ∧
    (∃ v a, (v,a) ∈ run x .qualitySurvives ∧ money a = (true,true)) ∧
    (∃ v a, (v,a) ∈ run x .qualitySurvives ∧ a.current.units = some 1) ∧
    ¬∃ v a, (v,a) ∈ run x .qualitySurvives ∧ money a = (true,true) ∧ a.current.units = some 1 := by
  intro x
  let yes : Version := ⟨true,true,false,false⟩
  let no := AmountQuality.version false
  refine ⟨rfl,rfl,⟨yes,record x .qualitySurvives yes,by decide,rfl⟩,
    ⟨no,record x .qualitySurvives no,.head _,rfl⟩,?_⟩
  rintro ⟨v,a,m,h,j⟩
  have g := (noMix m (by decide : 0 < 1) j).1
  exact Bool.false_ne_true (g.symm.trans (congrArg Prod.snd h))



def placeFile (p : Evidence) : Input :=
  ⟨[],two PlaceRelease.Tests.base,
    ⟨{pact := ⟨p,73,41,[⟨true,false,false⟩],5,30⟩},[],.unknown⟩,
    PlaceRelease.Tests.misplaced,PlaceRelease.Tests.cut⟩

def pendingPlace := decided (placeFile .no) .unknown .unknown
def paidAtPlace := placeFile .yes

theorem place17 :
    result (placeFile .no) = (.one (true,false),.missing,.one 1,.one 1) ∧
    (report pendingPlace).inspection = ⟨true,true,true,.no,true⟩ ∧
    (report pendingPlace).extra = 0 ∧ (report pendingPlace).faulty = false ∧
    (report pendingPlace).goods = (placeFile .no).f.goods ∧
    result pendingPlace = (.one (true,false),.missing,.differs,.differs) ∧
    brief pendingPlace =
      [(AmountQuality.version false,none,some 1,some 1,(true,false),some 1),
       (AmountQuality.version true,none,some 0,some 0,(true,false),some 0)] ∧
    result (AmountQuality.quality pendingPlace true) = (.one (true,false),.missing,.differs,.one 1) ∧
    result paidAtPlace = (.one (true,true),.one 0,.one 0,.one 0) := by
  repeat' first | apply And.intro | rfl

theorem oldPlace (w : Accepted.View) (z : JointAnswer.Pair) :
    (∃ v : Version, ∃ a, v.pact = true ∧ (v,a) ∈ run paidAtPlace w ∧ a.initial.tender = z) ↔
    z ∈ (PlaceRelease.review w (some PlaceRelease.Tests.special)
      PlaceRelease.Tests.misplaced PlaceRelease.Tests.cut).joint.cases :=
  place_iff (x := paidAtPlace) ((check_iff _).mp rfl)
    ((Accepted.entered_iff ..).mp rfl) w true rfl rfl PlaceRelease.Tests.special rfl rfl z

def amounts (fee damages : Nat) : Input :=
  let p := PlaceRelease.Tests.fee
  let d := PlaceRelease.Tests.loss
  {paidAtPlace with f := {paidAtPlace.f with awards :=
    [{d with what := {d.what with paid := damages}},{p with what := {p.what with paid := fee}}]}}

theorem placeShortfall :
    result (amounts 5 30) = (.one (true,true),.one 0,.one 0,.one 0) ∧
    result (amounts 4 30) = (.one (false,false),.missing,.one 1,.one 1) ∧
    result (amounts 4 31) = (.one (false,false),.missing,.one 1,.one 1) ∧
    result (amounts 5 31) = (.one (true,true),.one 0,.one 0,.one 0) ∧
    (report (amounts 4 31)).lines.map (fun l => l.current) = [⟨4,1,0⟩,⟨30,0,1⟩] := by
  repeat' first | apply And.intro | rfl

def alteredPlace (rs : List Standard.Rule) : Input :=
  {pendingPlace with f := {pendingPlace.f with order := {pendingPlace.f.order with atPlace := rs}}}

def alien : Input :=
  let g := eight.f.goods
  {eight with f := {eight.f with goods := {g with act :=
    {g.act with what := {g.act.what with object := .thing 16}}}}}

theorem boundaries :
    let unknown := report (alteredPlace [])
    let clash := report (alteredPlace [⟨.term,7⟩,⟨.law,8⟩])
    unknown.inspection.place = .unknown ∧ clash.inspection.place = .conflict ∧
    unknown.cases = [] ∧ clash.cases = [] ∧
    (report alien).inspection = ⟨false,false,true,.no,true⟩ ∧ (report alien).cases = [] ∧
    check {eight with ss := [(1,⟨order,true⟩)]} = false ∧
    check {eight with ss := eight.ss ++ [(1,⟨order,false⟩),(2,⟨order,false⟩)]} = false ∧
    check {eight with f := {eight.f with otherGround := true}} = false ∧
    check {eight with f := {eight.f with goods := {eight.f.goods with received := false}}} = false ∧
    check {eight with t := ⟨7,1⟩} = false ∧
    check (alteredPlace [⟨.term,8⟩]) = false := by
  repeat' first | apply And.intro | rfl



theorem emptyAttack :
    (∀ b, (record alien .qualitySurvives (AmountQuality.version b)).current.units = some 1) ∧
    ¬ Domain alien ∧ remaining alien .qualitySurvives = .empty ∧
    remaining alien .qualitySurvives ≠ .one 1 := by
  refine ⟨fun b => ?_,?_,rfl,by decide⟩
  · cases b <;> rfl
  · rw [← check_iff]; decide



theorem singleBill :
    let f := {eight.f with awards := [lossWire]}
    let s := two ⟨.usual,.no,0,3⟩
    let x := {eight with f := f, s := s, u := {eight.u with clause :=
      {clause with pact := {clause.pact with penalty := 0}}}}
    let c := (active .yes).u.clause
    let y := {x with u := {(active .yes).u with clause := {c with pact := {c.pact with penalty := 0}}}}
    x.f.awards = y.f.awards ∧ Full s f eight.t ∧ ¬BothPaid s f eight.t ∧
    result x = (.one (false,false),.missing,.differs,.missing) ∧
    result y = (.one (false,true),.one 0,.one 0,.one 0) := by
  refine ⟨rfl,(settled_iff ..).mp rfl,?_,rfl,rfl⟩
  rw [← both_iff]; decide

end Tests
end Dogma.DeliveryConsensus
