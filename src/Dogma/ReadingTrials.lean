import Dogma.JoinedPublic
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

namespace Dogma.Repeat.Pathway.Tests
open Revision Integrated Integrated.Tests Revision.Comparison Common Dogma.Pilot

def baseCase := request (pair "B1239d" 2 0 none none)
def filing : Plan := ⟨context,.fullDocument,.filing1239⟩
def proportion : Plan := ⟨context,.recorded,.proportional⟩
def receiptOnly : Plan := ⟨context,.recorded,.receipt1238⟩
def act : Step := ⟨110,7,4,⟨4,5⟩,4,2,.submit,2⟩
def choose : Step := ⟨103,7,4,⟨4,5⟩,4,2,.choose .debtor,0⟩
def one : Step := ⟨5,7,4,⟨4,6⟩,2,4,.pay .debtor,1⟩
def oneMore : Step := {one with id:=7,atTime:=⟨4,8⟩}
def payBack : Step := ⟨6,7,4,⟨4,7⟩,1,2,.restore,1⟩
def again : Step := {payBack with id:=8,atTime:=⟨4,9⟩}
def receive : Step := {one with kind:=.pay .creditor,byWhom:=1}
inductive Verdict where
  | stops (id : Nat) (why : Refusal)
  | accepted (paid returned : Nat) (a : Outcome)
  deriving Repr, DecidableEq

def decidePath (q : Plan) (rs : List Step) (i : Integrated.Request := baseCase)
    (s : Supplement := quiet) :=
  (Public.evaluate (.pathway i s ⟨4,10⟩ q rs) : Option Dossier).map fun d =>
   d.versions.map fun v =>
    match v.result with
    | .error f => Verdict.stops f.step.id f.reason
    | .ok u => Verdict.accepted u.h.actual.paid u.h.returned (assess u.h q v.rights)

theorem early :
    decidePath filing [act,payBack] = some [.accepted 0 1 (.due 2 1 2 1)] ∧
    decidePath {filing with election:=.recorded} [act,payBack] = some [.stops 6 .noGround] ∧
    decidePath {filing with election:=.recorded} [choose,{act with atTime:=⟨4,6⟩},payBack] =
      some [.accepted 0 1 (.due 2 1 2 1)] ∧
    decidePath {filing with trigger:=.receipt1238} [act,payBack] = some [.stops 6 .noGround] ∧
    decidePath proportion [one,payBack] = some [.accepted 1 1 (.due 2 1 1 0)] ∧
    decidePath receiptOnly [one] = some [.accepted 1 0 (.partialReceipt 1 2)] ∧
    decidePath receiptOnly [one,payBack] = some [.stops 6 .noGround] ∧
    decidePath {receiptOnly with trigger:=.firstReceipt} [one,payBack,again] =
      some [.accepted 1 2 (.due 2 1 2 0)] ∧
    decidePath {receiptOnly with trigger:=.fullReceipt} [one,payBack,again] =
      some [.stops 6 .noGround] := by
  repeat' first | apply And.intro | rfl

theorem withoutReuse :
    decidePath proportion [one,payBack,again] = some [.stops 8 .noGround] ∧
    decidePath proportion [one,payBack,oneMore,again] = some [.accepted 2 2 (.due 2 1 2 0)] ∧
    decidePath proportion [one,payBack,again,oneMore] = some [.stops 8 .noGround] ∧
    decidePath proportion [one,payBack,oneMore,{again with id:=6}] = some [.stops 6 .notLinked] ∧
    decidePath proportion [one,payBack,oneMore,{again with id:=4}] = some [.stops 4 .notLinked] ∧
    decidePath proportion [one,{payBack with toWhom:=3}] = some [.stops 6 .notLinked] ∧
    decidePath proportion [one,{payBack with source:=3}] = some [.stops 6 .notLinked] ∧
    decidePath proportion [one,{payBack with debt:=1}] = some [.stops 6 .notLinked] ∧
    decidePath proportion [one,{payBack with atTime:=one.atTime}] = some [.stops 6 .notLinked] ∧
    decidePath proportion [one,{payBack with atTime:=⟨5,1⟩}] = some [.stops 6 .notLinked] ∧
    decidePath proportion [{one with sum:=3}] = some [.stops 5 .excess] ∧
    decidePath filing [act,receive] = some [.stops 5 .noGround] ∧
    decidePath filing [receive] = some [.accepted 1 0 .refund] := by
  repeat' first | apply And.intro | rfl

theorem filedBefore :
    decidePath filing [act,one] = some [.accepted 1 0 (.due 2 1 2 2)] ∧
    decidePath filing [one,{act with atTime:=⟨4,7⟩}] = some [.stops 110 .noGround] ∧
    decidePath filing [one,{act with atTime:=⟨4,7⟩,sum:=1}] =
      some [.accepted 1 0 .partialFiling] ∧
    decidePath filing [one,{act with atTime:=⟨4,6⟩}] = some [.stops 110 .notLinked] ∧
    decidePath filing [act] baseCase {quiet with noDemand:=true} = some [.stops 110 .noGround] ∧
    decidePath receiptOnly [one] knows = some [.stops 5 .noGround] ∧
    decidePath {receiptOnly with notice:=letter} [one] knows =
      some [.accepted 1 0 (.due 2 1 1 1)] ∧
    decidePath {receiptOnly with notice:=cause} [one] baseCase {quiet with avertible:=.unknown} =
      some [.stops 5 .noGround,.accepted 1 0 (.partialReceipt 1 2)] ∧
    decidePath receiptOnly [one] baseCase delivered = some [] ∧
    decidePath receiptOnly [] (two 1) = none := by
  repeat' first | apply And.intro | rfl

def dated (t : Moment) (rs : List Step) :=
  (Public.evaluate (.pathway baseCase quiet t filing rs) : Option Dossier).map fun d =>
    d.versions.map fun v => v.result.toOption.map (·.last)

theorem cut :
    dated ⟨0,0⟩ []=none ∧ dated ⟨4,3⟩ []=none ∧ dated ⟨4,3⟩ [act]=none ∧
    dated ⟨4,4⟩ []=some [some ⟨4,4⟩] ∧ dated ⟨4,4⟩ [act]=some [none] ∧
    dated ⟨4,5⟩ [act]=some [some ⟨4,5⟩] ∧
    dated ⟨4,6⟩ [act,payBack]=some [none] ∧
    dated ⟨4,7⟩ [act,payBack]=some [some ⟨4,7⟩] := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.Pathway.Tests
