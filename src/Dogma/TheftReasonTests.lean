import Dogma.TheftReasonBridge
import Dogma.TheftOnceTests
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6000000

namespace Dogma.Impediment.Delay.Theft.Reason.Tests
open Redress.Delay
open Redress.Fault.Trials (day)
open Dogma.Impediment.Delay.Theft.Tests (test culprit careful adjacent)



def episode (t : Moment) (g : File) : Case :=
  let x := test t g
  {x with price := {x.price with damage := {x.price.damage with linked := false}}}

def unresolved := {culprit with grade := none, close := none}
def sample := episode ⟨2,1⟩ unresolved
def inspect (x : Case) (u : Onset := .late) :=
  answers .tieRemains u .difference .established x (substantiated x)

def trace (zs : List Decision) :=
  zs.map fun z => (z.responsible,z.risk,z.byDelay,z.byTheft,z.total)

theorem original :
    sample.calendar.due = ⟨2,0⟩ ∧ sample.theft.when = ⟨2,1⟩ ∧
    sample.price.damage.linked = false ∧ sample.theftCaused = true ∧
    Redress.Fault.resolve .business .text sample.failure sample.atCut = .pending ∧
    frame sample = true ∧ start sample = true ∧ complete sample = false ∧
    hear .tieRemains .late sample = none ∧ hear .tieRemains .liable sample = none ∧
    lateClaim sample = none ∧ accidentClaim sample .liable = none ∧
    (accidentClaim sample .late).map (fun b => (b.debtor,b.creditor,b.source,b.units)) =
      some (3,2,7,40) ∧
    (inspect sample).map (fun z => (z.missed,z.storage,z.fate,z.duty)) =
      [(true,.diligent,.noPerformance,some (bill sample)),
       (true,.diligent,.noPerformance,some (bill sample))] ∧
    summary (inspect sample) = ⟨.unknown,.yes,.no,.yes,.yes⟩ ∧
    summary (inspect sample .liable) = ⟨.unknown,.unknown,.no,.unknown,.unknown⟩ ∧
    trace (inspect sample) = [(false,true,false,true,40),(true,true,false,true,40)] ∧
    trace (inspect sample .liable) = [(false,false,false,false,0),(true,true,false,true,40)] := by
  repeat' first | apply And.intro | rfl



theorem realFiles (r u v m z) :
    z ∈ answers r u v m sample (substantiated sample) ↔
    ∃ g : File, g.breach = sample.failure.breach ∧
      (hear r u {sample with failure := g}).map project = some z := by
  apply completions r u v m sample z rfl rfl rfl
  intro i
  cases i
  · exact ⟨{sample.failure with review := careful.review},rfl,rfl⟩
  · exact ⟨{sample.failure with grade := culprit.grade},rfl,rfl⟩

def noLink := {sample with theftCaused := false}
def both := {sample with price := {sample.price with
  damage := {sample.price.damage with linked := true}}}
def closed := {sample with failure := {sample.failure with close := some (day 8)}}

theorem changed :
    hear .tieRemains .late noLink = none ∧ accidentClaim noLink .late = none ∧
    summary (inspect noLink) = ⟨.unknown,.yes,.no,.no,.no⟩ ∧
    (inspect noLink).map Decision.total = [0,0] ∧
    summary (inspect both) = ⟨.unknown,.yes,.unknown,.yes,.yes⟩ ∧
    trace (inspect both) = [(false,true,false,true,40),(true,true,true,true,40)] ∧
    trace (inspect {both with theftCaused := false}) =
      [(false,true,false,false,0),(true,true,true,false,40)] ∧
    Redress.Fault.resolve .business .text closed.failure closed.atCut = .burden ∧
    (hear .tieRemains .liable closed).map Result.total = some 40 ∧
    trace (inspect closed .liable) = [(true,true,false,true,40)] := by
  repeat' first | apply And.intro | rfl

def pausedNow (x : Case) (prevents : Bool) : Case :=
  let c := x.calendar
  {x with calendar := {c with barriers :=
    [⟨c.debt,⟨0,1⟩,x.theft.when,day 7,prevents,false⟩]}}

theorem boundaries :
    trace (inspect (episode ⟨1,9⟩ unresolved)) = [(false,false,false,false,0)] ∧
    trace (inspect (episode ⟨2,0⟩ unresolved)) = [(false,false,false,false,0)] ∧
    trace (inspect (pausedNow sample true)) =
      [(false,false,false,false,0),(true,false,false,false,0)] ∧
    trace (inspect (pausedNow sample false)) = trace (inspect sample) ∧
    trace (inspect (pausedNow adjacent true)) = [(true,false,true,false,40)] ∧
    trace (inspect adjacent) = [(true,true,true,true,40)] ∧
    inspect {test (day 4) with calendar := {sample.calendar with barriers :=
      [⟨sample.calendar.debt,⟨0,1⟩,day 3,⟨3,1⟩,true,false⟩]}} = [] := by
  repeat' first | apply And.intro | rfl

def review (x : Case) (p : Papers) (m : ProofMode := .established)
    (v : Defence := .difference) :=
  answers .tieRemains .late v m x p

def docs := substantiated sample
def same := {docs with sameIfTimely := ⟨day 8,.yes⟩}
def couldBe := {docs with sameIfTimely := ⟨day 8,.unknown⟩}
def after := {docs with fromTheft := ⟨⟨8,1⟩,.yes⟩}
def absent := {docs with fromTheft := ⟨day 8,.no⟩}

theorem defence :
    trace (review sample same) = [(false,true,false,false,0),(true,true,false,false,0)] ∧
    trace (review sample same .established .without) = trace (inspect sample) ∧
    summary (review sample couldBe .possible) = ⟨.unknown,.yes,.no,.unknown,.unknown⟩ ∧
    summary (review sample couldBe) = ⟨.unknown,.yes,.no,.yes,.yes⟩ ∧
    trace (review adjacent {(substantiated adjacent) with sameIfTimely := ⟨day 8,.yes⟩}) =
      [(true,true,false,false,0)] ∧
    (inspect sample).map (capped (some 0) .followsLiability) = [0,0] ∧
    (inspect sample).map (capped (some 0) .separateRisk) = [40,40] ∧
    (inspect sample).map (capped (some 40) .followsLiability) = [40,40] := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    summary (review sample after) = ⟨.unknown,.yes,.no,.no,.no⟩ ∧
    summary (review sample after .possible) = ⟨.unknown,.yes,.no,.unknown,.unknown⟩ ∧
    summary (review sample absent .possible) = ⟨.unknown,.yes,.no,.no,.no⟩ ∧
    summary (review sample {docs with presence := ⟨day 8,.unknown⟩}) =
      ⟨.unknown,.yes,.no,.no,.no⟩ ∧
    review sample {docs with fromTheft := ⟨day 8,.conflict⟩} = [] ∧
    review sample {docs with accidental := ⟨day 8,.no⟩} = [] ∧
    review sample {docs with accidental := ⟨day 2,.yes⟩} = [] ∧
    review sample {docs with harm := {docs.harm with id := 12}} = [] ∧
    review sample {docs with event := {docs.event with when := day 3}} = [] ∧
    trace (review adjacent {(substantiated adjacent) with fromDelay := ⟨day 8,.unknown⟩}) =
      [(true,true,false,true,40)] ∧
    trace (review adjacent {(substantiated adjacent) with fromTheft := after.fromTheft}) =
      [(true,true,true,false,40)] ∧
    trace (review adjacent {(substantiated adjacent) with
      fromTheft := after.fromTheft
      fromDelay := ⟨day 7,.yes⟩}) = [(true,true,false,false,0)] := by
  repeat' first | apply And.intro | rfl



def stranger := {sample with holder := {sample.holder with holder := 2}}
def gone := {sample with calendar := {sample.calendar with stops :=
  [(⟨0,1⟩,sample.theft.when)]}}
def contradiction := {sample with failure := {sample.failure with
  wrongful := ⟨day 5,.conflict⟩}}

theorem counterexamples :
    (accidentClaim stranger .late).map Bond.units = some 40 ∧
    inspect stranger = [] ∧
    (accidentClaim gone .late).map Bond.units = some 40 ∧
    inspect gone = [] ∧
    initialAnswer contradiction = .conflict ∧ inspect contradiction = [] ∧
    (summary (inspect contradiction)).payable = .conflict ∧
    (accidentClaim sample .late).map Bond.units = some 40 ∧
    (review sample same).map Decision.total = [0,0] ∧
    (review sample after).map Decision.total = [0,0] ∧
    (inspect sample .liable).map Decision.total = [0,40] := by
  repeat' first | apply And.intro | rfl

def price40 (x : Case) (p : Papers) (u := Onset.late) :=
  full .tieRemains u .difference x p

theorem money :
    sample.price.damage.units = 40 ∧
    docs.fromDelay.fact = .no ∧ docs.fromTheft.fact = .yes ∧
    price40 sample docs = .yes ∧ price40 sample docs .liable = .unknown ∧
    price40 sample same = .no ∧ price40 sample after = .no ∧
    price40 sample {docs with fromTheft := ⟨day 8,.conflict⟩} = .conflict ∧
    price40 both (substantiated both) = .yes ∧
    price40 both {(substantiated both) with fromTheft := after.fromTheft} = .unknown ∧
    price40 (pausedNow both true) (substantiated (pausedNow both true)) = .unknown ∧
    price40 (pausedNow sample true) (substantiated (pausedNow sample true)) = .no ∧
    trace (inspect (episode ⟨2,1⟩ careful)) = [(false,true,false,true,40)] ∧
    trace (inspect (episode ⟨2,1⟩ careful) .liable) = [(false,false,false,false,0)] ∧
    trace (inspect (episode ⟨2,1⟩ culprit) .liable) = [(true,true,false,true,40)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Impediment.Delay.Theft.Reason.Tests
