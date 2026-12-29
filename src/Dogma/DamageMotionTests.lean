import Dogma.DamageMotionTransfer
set_option autoImplicit false
namespace Dogma.DamageMotion.Tests
open Redress
open Redress.Fault.Trials (day yes)



def bond : Bond := ⟨17,40,8,.agreement,1,2,.doAct,.thing 9,1⟩
def bad : Fault.File :=
  {Fault.Trials.file true yes yes 6 with breach := ⟨bond,day 4,.defective⟩}
def loss : Loss := ⟨19,40,17,2,1,⟨4,1⟩,true,1,7⟩
def seen := day 6
def due (n : Nat) : Bond := ⟨19,40,17,.derived 17,1,2,.doAct,.money 1,n⟩
def prior (a c : Evidence) (q : Option Bool) :=
  Injury.Estimate.decideClaim 19 seen a c 7 q none
def old (l : Loss) := Injury.recovery ⟨bad,l,day 5⟩ (day 5) seen

theorem replayB996 :
    prior .yes .yes (some true) = .exact 7 ∧
    prior .unknown .yes (some true) = .unsettled ∧
    prior .no .yes (some true) = .noLoss ∧
    prior .yes .unknown (some true) = .unsettled ∧
    prior .yes .no (some true) = .causeMissing ∧
    prior .yes .conflict (some true) = .dispute ∧
    prior .yes .yes (some false) = .assess ∧
    prior .yes .yes none = .unsettled ∧
    old {loss with linked := false} = none ∧
    old {loss with units := 0} = none ∧
    old {loss with units := 5} = some (due 5) := by
  repeat' first | apply And.intro | rfl


theorem neighbour :
    old loss = some (due 7) ∧ old {loss with victim := 9} = none ∧
    old {loss with units := 5} = some (due 5) ∧
    old {loss with units := 5, victim := 9} = none := by
  repeat' first | apply And.intro | rfl

def title (fine : Nat) : Forfeit.Title :=
  ⟨bond,.quality,day 2,none,.money 1,⟨.contract,⟨fine,0,none⟩⟩⟩
def incident : Forfeit.Day := ⟨bad,1,false⟩
def announced : Notice := ⟨⟨5,1⟩,none,none⟩
def filed (e : Evidence) : Notice := {announced with support := some ⟨⟨5,2⟩,e⟩}
def answered (e : Evidence) : Notice := {filed .yes with reply := some ⟨⟨5,3⟩,e⟩}
def substantiated := some (filed .yes)
def harm : LossFile :=
  ⟨loss,day 5,day 5,⟨day 5,.yes⟩,⟨day 5,.yes⟩,some (day 5,true),none,substantiated,2⟩
def sample : Case := ⟨incident,title 3,day 5,none,harm⟩
def withLoss (l : LossFile) := {sample with harm := l}
def part (n : Notice) := withLoss {harm with objection := some n}
def ask (x : Case) := decideCase .reserve x seen .damages
def fine (x : Case) := decideCase .reserve x seen .penalty
def fixedFee := Result.grant (.penalty (title 3).chosen)
def pay (n : Nat) := Result.grant (.damages (due n))

theorem snapshot :
    Forfeit.pair .business .text (title 5) incident seen {loss with units := 90} =
      (.yes,some (due 90)) ∧
    Forfeit.pair .business .text (title 5) incident seen {loss with units := 90, linked := false} =
      (.yes,none) := by exact ⟨rfl,rfl⟩

theorem steps :
    burden sample (day 4) .damages .presence = none ∧
    decideCase .reserve sample (day 4) .damages = .outside ∧
    burden sample (day 5) .damages .presence = some (2,.yes) ∧
    burden sample (day 5) .damages .causation = some (2,.yes) ∧
    recordOf sample (day 5) .part = .silent ∧
    recordOf sample ⟨5,1⟩ .part = .alleged ∧
    mayRebut sample ⟨5,1⟩ .damages .part = some (2,1) ∧
    recordOf sample ⟨5,2⟩ .part = .filed .yes ∧
    finding sample ⟨5,2⟩ .part = none ∧
    decideCase .reserve sample ⟨5,2⟩ .damages = .pending ∧
    decideCase .risk sample ⟨5,2⟩ .penalty = .pending ∧
    finding sample seen .part = some .yes ∧
    gross sample seen = .exact 7 ∧ original sample seen = some (due 7) ∧
    ask sample = pay 5 ∧ fine sample = fixedFee := by
  repeat' first | apply And.intro | rfl


theorem witness (m : Policy) :
    phase sample seen = .decided ∧ Fails m (weight sample seen .liability) ∧
    Fails m (weight sample seen .admissibility) ∧
    (∀ p, burden sample seen .damages p = some (2,.yes)) ∧
    standardAt sample seen = some true ∧ sample.title.chosen = (title 3).chosen ∧
    ∃ k, Deduction m sample seen k ∧ Timely sample seen ∧
      Forfeit.pair .business .text sample.title sample.day (cutOff sample seen)
        (residual sample k).loss = (.yes,some (due 5)) := by
  apply (paired_iff m sample seen (due 5) (title 3).chosen).mp
  exact ⟨rfl,rfl⟩

def presence (a : Evidence) := withLoss {harm with presence := ⟨day 5,a⟩}
def causal (a : Evidence) := withLoss {harm with causation := ⟨day 5,a⟩}
def risk (x : Case) := decideCase .risk x seen .damages

theorem two_points :
    original (presence .unknown) seen = some (due 7) ∧
    original (causal .unknown) seen = some (due 7) ∧
    burden (presence .unknown) seen .damages .presence = some (2,.unknown) ∧
    burden (presence .unknown) seen .damages .causation = some (2,.yes) ∧
    ask (presence .unknown) = .unclear (.proof .presence) ∧
    ask (causal .unknown) = .unclear (.proof .causation) ∧
    risk (presence .unknown) = .shortfall .presence ∧
    risk (causal .unknown) = .shortfall .causation ∧
    ask (presence .no) = .negative .presence ∧
    ask (causal .no) = .negative .causation ∧
    risk (causal .conflict) = .conflict (.proof .causation) ∧
    burden (causal .unknown) seen .penalty .causation = none ∧
    fine (causal .unknown) = fixedFee ∧ fine (presence .no) = fixedFee := by
  repeat' first | apply And.intro | rfl

theorem contest :
    ask (part announced) = pay 7 ∧
    ask (part (filed .yes)) = pay 5 ∧
    ask (part (filed .no)) = pay 7 ∧
    ask (part (filed .unknown)) = .unclear (.defence .part) ∧
    risk (part (filed .unknown)) = pay 7 ∧
    risk (part (filed .conflict)) = .conflict (.defence .part) ∧
    ask (part (answered .no)) = pay 5 ∧
    ask (part (answered .yes)) = pay 7 ∧
    ask (part (answered .unknown)) = .unclear (.defence .part) ∧
    ask (part (answered .conflict)) = .conflict (.defence .part) ∧
    fine (part (filed .conflict)) = fixedFee := by
  repeat' first | apply And.intro | rfl

def ground (n : Notice) := {sample with common := some n}
def barred := withLoss {harm with bar := substantiated}

theorem distinct_defences :
    mayRebut (ground announced) seen .damages .liability = none ∧
    mayRebut (ground (filed .yes)) seen .damages .liability = some (2,1) ∧
    mayRebut barred seen .damages .admissibility = some (2,1) ∧
    mayRebut barred seen .penalty .part = none ∧
    ask (ground announced) = pay 5 ∧ fine (ground announced) = fixedFee ∧
    ask (ground (filed .yes)) = .excluded .liability ∧
    fine (ground (filed .yes)) = .excluded .liability ∧
    finding (ground (filed .yes)) seen .part = some .yes ∧
    ask (ground (answered .yes)) = pay 5 ∧ fine (ground (answered .yes)) = fixedFee ∧
    ask (ground (filed .unknown)) = .unclear (.defence .liability) ∧
    fine (ground (filed .unknown)) = .unclear (.defence .liability) ∧
    ask barred = .excluded .admissibility ∧ fine barred = fixedFee ∧
    fine {sample with title := {title 3 with cause := .delay}} = .noSource .penalty := by
  repeat' first | apply And.intro | rfl

def liabilityFact (e : Evidence) :=
  {sample with day := {incident with file := {bad with wrongful := ⟨day 4,e⟩}}}
theorem file_separate :
    ask (liabilityFact .no) = .notLiable ∧ fine (liabilityFact .no) = .notLiable ∧
    risk (liabilityFact .unknown) = .unclear .file ∧
    fine (liabilityFact .conflict) = .conflict .file ∧
    finding (ground (filed .unknown)) seen .liability = some .unknown ∧
    risk (ground (filed .unknown)) = pay 5 ∧
    decideCase .risk (ground (filed .unknown)) seen .penalty = fixedFee ∧
    decideCase .reserve {sample with day := {incident with file := {bad with close := none}}}
      (day 20) .damages = .pending := by
  repeat' first | apply And.intro | rfl

def challenge (k : Nat) := withLoss {harm with disputed := k}
theorem boundaries :
    ask (challenge 0) = pay 7 ∧ ask (challenge 6) = pay 1 ∧
    ask (challenge 7) = .exhausted ∧ ask (challenge 8) = .overstatement ∧
    fine (challenge 8) = fixedFee ∧
    ask (withLoss {harm with standard := none}) = .valuation .unsettled ∧
    ask (withLoss {harm with standard := some (day 5,false)}) = .valuation .assess ∧
    ask (withLoss {harm with loss := {loss with linked := false}}) = .noSource .damages ∧
    ask (withLoss {harm with loss := {loss with units := 0}}) = .noSource .damages := by
  repeat' first | apply And.intro | rfl



theorem adversarial :
    ask (part {announced with support := some ⟨day 5,.yes⟩}) = pay 7 ∧
    ask (part {filed .yes with reply := some ⟨day 5,.yes⟩}) = pay 5 ∧
    decideCase .reserve (part {announced with support := some ⟨day 7,.yes⟩})
      (day 8) .damages = pay 7 ∧
    decideCase .reserve (part {filed .yes with reply := some ⟨day 7,.yes⟩})
      (day 8) .damages = pay 5 ∧
    ask (withLoss {harm with loss := {loss with victim := 9}}) = .noSource .damages ∧
    fine (withLoss {harm with loss := {loss with victim := 9}}) = fixedFee ∧
    ask (part announced) ≠ ask sample ∧ fine (part announced) = fine sample ∧
    ask (challenge 8) ≠ ask (challenge 7) := by
  repeat' first | apply And.intro | rfl | decide

end Dogma.DamageMotion.Tests
