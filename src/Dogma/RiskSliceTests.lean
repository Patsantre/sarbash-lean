import Dogma.RiskSlice
import Dogma.AssignmentLocalTests
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 44000

namespace Dogma.RiskSlice
open Cession Offset Offset.Triangle Offset.Triangle.ByAssignment
open Offset.Triangle.ByAssignment.Current Offset.Triangle.ByAssignment.Current.Papers
open Offset.LocalKey

namespace Tests
open Forms
open Papers.Trials (base caseOf whenAt e u l claim)
open Verified.Trial (cap)
open Papers.Local.Tests (numbered paper pair doc)

def agreed : Facts := ⟨true,true,true⟩
def knew : Facts := ⟨true,false,true⟩
def subject : Accepted :=
  let y := named base.f
  {y with opposite := {y.opposite with units := 1}}

def limited : Pact := ⟨subject,some 1,.yes,.yes,.yes⟩
def entire : Pact := {limited with limit := none}
def knownOnly : Pact := {limited with agreed := .no}
def one (p : Pact := limited) (q : Nat := 40) : Input :=
  {history := ⟨base,none⟩, pact := p, firstDoc := some (paper q 9)}
def single := one limited
def casesOf (d : Input) (r : Reading := .byTitle) :=
  (evaluate d r).map Prod.snd
def short (d : Input) (r : Reading := .byTitle) :=
  (casesOf d r).map fun o =>
    (o.risk.possible,o.risk.buyerMax,o.risk.sellerMax,o.actual.one,o.actual.two,o.buyer,o.seller)
def debtor (d : Input) := (casesOf d).map fun o => (o.actual,o.left,o.firstBalance,o.secondBalance)

theorem amounts :
    evaluate single .byTitle = [(agreed,⟨⟨50,1,49⟩,⟨40,0⟩,1,39,20,10,none⟩)] ∧
    short single .general = [(50,0,50,40,0,0,40)] ∧
    short single .statedOnly = [(50,1,49,40,0,1,39)] ∧
    short (one entire) = [(50,50,0,40,0,40,0)] ∧
    short (one entire) .statedOnly = [(50,0,50,40,0,0,40)] ∧
    evaluate (one knownOnly) .byTitle = [(knew,⟨⟨50,0,50⟩,⟨40,0⟩,0,40,20,10,none⟩)] ∧
    short (one {limited with aware := .no}) = [(50,0,50,40,0,0,40)] ∧
    short (one {limited with lawful := .no}) = [(50,0,50,40,0,0,40)] ∧
    short {single with firstDoc := none} = [(50,1,49,0,0,0,0)] := by
  repeat' first | apply And.intro | rfl

theorem thresholds :
    short (one limited 1) = [(50,1,49,1,0,1,0)] ∧
    short (one limited 2) = [(50,1,49,2,0,1,1)] ∧
    short (one {limited with limit := some 0}) = [(50,0,50,40,0,0,40)] ∧
    short (one {limited with limit := some 51} 99) = [(50,50,0,50,0,50,0)] ∧
    short (one {limited with subject := named (numbered 8).f}) = [(50,0,50,40,0,0,40)] ∧
    short (one {limited with subject := named (numbered 9 19).f}) = [(50,0,50,40,0,0,40)] ∧
    short (one {limited with subject := {subject with move := {subject.move with id := 7}}}) =
      [(50,0,50,40,0,0,40)] := by
  repeat' first | apply And.intro | rfl

def again (q : Document) : Document := {q with n := {q.n with uid := 39}}
def twice (p : Pact) := {one p with secondDoc := some (again (paper 40 9))}
def other (x : Docket) : Other := ⟨x.f.counter,x.f.basis,x.f.arose,x.f.available,x.bars⟩
def both (p : Pact) : Input :=
  {one p with
    history := ⟨base,some (other (numbered 9 19))⟩
    secondDoc := some (again (paper 40 9 (some 19)))}

theorem repeatAndDifferent :
    short (twice limited) = [(50,1,49,40,10,1,49)] ∧
    debtor (twice limited) = [(⟨40,10⟩,10,0,none)] ∧
    short (twice entire) = [(50,50,0,40,10,50,0)] ∧
    short (both limited) = [(60,1,59,40,20,1,59)] ∧
    debtor (both limited) = [(⟨40,20⟩,0,10,some 30)] ∧
    short (both entire) = [(60,50,50,40,20,40,20)] ∧
    short (both knownOnly) = [(60,0,60,40,20,0,60)] ∧
    short {single with secondDoc := single.firstDoc} = [] ∧
    short {single with history := ⟨base,some (other base)⟩} = [] := by
  repeat' first | apply And.intro | rfl




theorem counterexample :
    normalize subject = named base.f ∧ subject.opposite.units = 1 ∧
    Local.risk base .accepted [subject] true = .ok (.ok (.ok .no)) ∧
    (forecast single .byTitle) = [(agreed,⟨50,1,49⟩)] ∧
    (forecast (one entire) .byTitle) = [(agreed,⟨50,50,0⟩)] ∧
    (let d := both entire
     let l := Limits.mk 50 50 60
     let c := Cover.mk 60 0 false
     forecast d .byTitle = [(agreed,⟨60,50,50⟩)] ∧
       burden c (leftFirst l).1 (leftFirst l).2 = 10 ∧
       burden c (rightFirst l).1 (rightFirst l).2 = 50 ∧
       10 < worst l c) := by
  repeat' first | apply And.intro | rfl | decide

theorem uncertainty :
    short (twice {limited with lawful := .unknown}) =
      [(50,0,50,40,10,0,50),(50,1,49,40,10,1,49)] ∧
    short (twice {limited with agreed := .unknown}) =
      [(50,0,50,40,10,0,50),(50,1,49,40,10,1,49)] ∧
    short (twice {limited with aware := .unknown}) =
      [(50,0,50,40,10,0,50),(50,1,49,40,10,1,49)] ∧
    short (twice {limited with lawful := .conflict}) = [] ∧
    short {single with logComplete := .unknown} = [] ∧
    forecast {single with logComplete := .unknown} .byTitle = [(agreed,⟨50,1,49⟩)] := by
  repeat' first | apply And.intro | rfl

def restrict (k : Nat) : Input := {single with history := ⟨{base with controls := cap k},none⟩}
theorem statementLimits :
    short (restrict 3) = [(6,1,5,0,0,0,0)] ∧
    short {restrict 3 with firstDoc := some (paper 3 9)} = [(6,1,5,3,0,1,2)] ∧
    short {restrict 3 with firstDoc := some (paper 3 9),secondDoc := some (again (paper 3 9))} =
      [(6,1,5,3,3,1,5)] ∧
    short (restrict 0) = [(0,0,0,0,0,0,0)] ∧
    Local.answer {base with controls := cap 3} (paper 40 9) = .ok (.ok (.ok .prohibited)) := by
  repeat' first | apply And.intro | rfl


def atFile (x : Docket) : Input := {single with history := ⟨x,none⟩}
def timed (b a : Moment) (term : Term) (v : Cut.View) :=
  short (atFile (whenAt b a term v))
def denied := [(0,0,0,0,0,0,0)]
def posted := [(50,1,49,40,0,1,39)]



theorem receipt :
    (let f := (whenAt e e (.on e) .realBefore).f
     Cut.boundary f.mail f.price.event.move (day 20) = .received u) ∧
    timed e e (.on e) .realBefore = posted ∧
    timed e e (.on u) .realBefore = denied ∧
    timed e e (.on u) .list321 = denied ∧
    timed e e (.on u) .words322 = denied ∧
    timed e l .demand .realBefore = denied ∧
    timed e l .demand .list321 = posted ∧
    timed u u .demand .list321 = denied ∧
    timed u u .demand .words322 = posted ∧
    timed l l .demand .words322 = denied ∧
    timed e u .missing .codeStrict = posted ∧
    timed u u .missing .codeInclusive = posted ∧
    short (atFile (Papers.Trials.block (Window.Probes.barUntil 11))) = denied ∧
    short (atFile {Papers.Trials.block (Window.Probes.barUntil 11) with recall := .someEarlier}) = posted := by
  repeat' first | apply And.intro | rfl

def unmarked (d : Input) := {d with firstDoc := some (paper 40 9 none)}
def uncertain := {base with bars := {base.bars with complete := .unknown}}
def incoming (d : Input) := inspectDoc d d.history.first d.firstDoc
def otherBasis := {base with f := {base.f with price :=
  {base.f.price with event := {base.f.price.event with cause := .inheritance 30 true}}}}

theorem documents :
    short (unmarked single) = [] ∧
    incoming (unmarked single) = some (.error .incomplete) ∧
    short {unmarked single with catalogue := .yes} = posted ∧
    incoming {unmarked (both limited) with catalogue := .yes} = some (.error .ambiguous) ∧
    incoming {single with catalogue := .yes, firstDoc := some (paper 40 9 (some 41))} =
      some (.error .absentActive) ∧
    incoming {single with firstDoc := some (paper 40 9 (some 41))} = some (.ok (.error .wrong)) ∧
    short {single with catalogue := .conflict} = [] ∧
    short {single with firstDoc := some ⟨statement 40 20,some 18⟩} = [(50,1,49,0,0,0,0)] ∧
    short {single with firstDoc := some ⟨statement 40 30 19,some 18⟩} = [(50,1,49,0,0,0,0)] ∧
    short {single with firstDoc := some ⟨{statement 40 with uid := 31},some 18⟩} = [] ∧
    short {atFile pair with firstDoc := some doc,pact := {limited with subject := named pair.f}} = posted ∧
    short (atFile uncertain) = [] ∧
    Local.opportunity uncertain = .ok (.error (.evidence .unknown)) ∧
    short (atFile (Papers.Trials.postbox (mail [] false))) = [] ∧
    Local.opportunity (Papers.Trials.postbox (mail [] false)) = .ok (.error (.mailbox .unknown)) ∧
    Local.opportunity (Papers.Trials.postbox (mail [])) = .ok (.error (.mailbox .absent)) ∧
    Local.opportunity {base with bars := pair.bars} = .ok (.error .counter) ∧
    short (atFile {base with f := {base.f with available := .unknown}}) = [] ∧
    short (atFile {base with f := {base.f with available := .conflict}}) = [] ∧
    short (atFile {base with known := day 19}) = [] ∧
    title otherBasis = .error .otherBasis ∧ short (atFile otherBasis) = [] := by
  repeat' first | apply And.intro | rfl

def finding : Warranty.Finding :=
  ⟨17,7,20,9,9,.objection 9,true,true,move⟩
def bill : Return.Cost := ⟨72,7,.objection 9,20,20,10,2,3,move⟩
def money : Money.EvidenceFile :=
  ⟨move,40,.equalUnit,.yes,.yes,[(subject,finding)],[(subject,bill)]⟩
def charged (d : Input) (f : Money.EvidenceFile) :=
  (Money.demand d .byTitle f).map fun v => v.2.2



theorem valuation :
    charged single money = [.due 26 5] ∧
    charged single {money with valuation := .entire} = [.due 40 5] ∧
    charged single {money with valuation := .unpriced} = [.assess] ∧
    charged single {money with finalLoss := .unknown} = [.assess] ∧
    charged single {money with complete := .unknown} = [.assess] ∧
    charged single {money with costs := money.costs ++ money.costs} = [.assess] ∧
    charged single {money with costs := [(subject,{bill with included := 9})]} = [.assess] ∧
    charged single {money with costs := [(named (numbered 9 19).f,bill)]} = [.assess] ∧
    charged single {money with findings := [(subject,{finding with known := 21})]} = [.assess] ∧
    charged single {money with findings := [(subject,{finding with attributable := false})]} = [.assess] ∧
    charged (one entire) money = [.outside] ∧
    charged {single with firstDoc := none} money = [.outside] ∧
    charged (both limited) money = [.assess] := by
  repeat' first | apply And.intro | rfl

theorem readings :
    ((alternatives (twice limited) .byTitle 1 .unknown).map
        fun (v,_,o) => (v,o.risk.sellerMax,o.seller)) = [(false,0,0),(true,49,49)] ∧
    alternatives single .byTitle 1 .conflict = [] ∧
    general (one {limited with agreed := .conflict}).history = some 50 ∧
    general (atFile uncertain).history = none ∧
    general (restrict 0).history = some 0 ∧
    general (both entire).history = some 60 := by
  repeat' first | apply And.intro | rfl

theorem reached : ∃ s, Checked (both entire).history s ∧
    Joint (both entire).history s 10 50 ∧ Joint (both entire).history s 50 10 ∧
    ¬ Joint (both entire).history s 40 40 := by
  have check : verified (both entire).history = (title base).toOption := rfl
  have yes : (title base).toOption.isSome = true := rfl
  cases y : (title base).toOption with
  | none => rw [y] at yes; contradiction
  | some s =>
    have h := (verified_iff ..).mp (check.trans y)
    have v : (verified (both entire).history).map (limits (both entire).history) =
        some ⟨50,50,60⟩ := rfl
    rw [check,y,Option.map,Option.some.injEq] at v
    refine ⟨s,h,?_⟩
    simp only [←joint_iff h.2.2.2,v,Feasible]
    decide

end Tests
end Dogma.RiskSlice
