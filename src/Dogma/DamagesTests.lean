import Dogma.DamagesAsk
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Injury.Selection.Trials
open Redress
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair payIn)
open Obligations.Damages.PenaltyRecovery (Kind Remedy)
open Obligations.Penalty (DamagesRule)
def t : Event := ⟨Forfeit.Trials.title.obligation,16,day 4,.missing⟩
def proveLoss (x : Nat) := {Cap.Trials.loss x with incident:=⟨t.obligation,t.stamp,.missing⟩}
def term (k : Kind) : Source := ⟨.clause 1,4,7,.yes,k⟩
def stated := term .alternative
def filing (p : Nat) (a : Phase) (k : Remedy) : Item Action :=
  ⟨p,4,⟨5,p⟩,⟨3,2,7,16,a,k,⟨5,p⟩,.yes⟩⟩
def firstDemand := filing 1 .filed .penalty
def other := filing 2 .filed .damages
def collected := filing 3 .collected .damages
def later := filing 4 .collected .penalty
def beforeTrial := [firstDemand,other]
def decided := beforeTrial ++ [collected]
def options (v es) := allowed v t (day 6) (day 6) es (some stated)
def course (v es x ps) :=
  settle v .after t (day 6) (day 6) es x (proveLoss 40) none pair ps

theorem limits :
    legacy 8 2 5 0 0=[2,5,7] ∧ remaining .before .offset 2 8 (some 5) 0 0=(2,3) ∧
    remaining .before .cumulative 2 8 (some 5) 0 0=(2,5) ∧
    remaining .before .chooseLoss 2 8 (some 5) 0 0=(0,5) ∧
    remaining .after .offset 800000 1000000 none 0 0=(800000,200000) ∧
    provisional .offset 800000 none=(800000,none) ∧
    provisional .exclusive 800000 none=(800000,some 0) ∧
    remaining .after .offset 2 5 none 0 0=(2,3) ∧
    remaining .after .exclusive 2 5 none 0 0=(2,0) ∧
    remaining .after .cumulative 2 5 none 0 0=(2,5) ∧
    remaining .after .chooseLoss 2 5 none 0 0=(0,5) ∧
    remaining .after .choosePenalty 2 5 none 0 0=(2,0) ∧
    compare 40 0 0=[50,0,50,1,0] ∧ compare 40 1 0=[49,0,50,0,0] ∧
    compare 40 1 1=[50,0,50,1,1] := by decide

theorem history :
    options .request beforeTrial=[.choosePenalty] ∧
    options .recovery beforeTrial=[.choosePenalty,.chooseLoss] ∧
    options .request decided=[.choosePenalty] ∧
    options .recovery decided=[.chooseLoss] ∧
    options .recovery (decided++[later])=[.chooseLoss] ∧
    options .request [filing 1 .intention .penalty,other]=[.chooseLoss] ∧
    options .recovery [filing 1 .transfer .penalty]=[.choosePenalty,.chooseLoss] ∧
    options .request [{firstDemand with what:={firstDemand.what with party:=5}},other]=[.chooseLoss] ∧
    options .request [{firstDemand with what:={firstDemand.what with episode:=4}},other]=[.chooseLoss] ∧
    options .request [{firstDemand with what:={firstDemand.what with known:=day 7}},other]=
      [.chooseLoss,.choosePenalty] ∧
    options .request [{firstDemand with what:={firstDemand.what with proof:=.conflict}},other]=[] ∧
    options .request [firstDemand,{other with time:=firstDemand.time}]=[] ∧
    options .request [other,firstDemand]=[] := by decide

theorem payments :
    course .request decided (some stated) []=[(.choosePenalty,(15,0))] ∧
    course .recovery decided (some stated) [payIn 8 9 3 5]=[(.chooseLoss,(0,35))] ∧
    course .request decided none [payIn 8 8 3 15]=[(.offset,(0,25))] ∧
    course .request decided none [payIn 8 8 4 15]=[(.offset,(15,25))] ∧
    course .request decided (some (term .exclusive)) [payIn 8 8 3 15]=[(.exclusive,(0,0))] ∧
    course .request decided (some {term .cumulative with basis:=.law 12})
      [payIn 8 8 3 15]=[(.cumulative,(0,40))] ∧
    course .request decided (some {term .cumulative with applies:=.unknown}) []=
      [(.offset,(15,25)),(.cumulative,(15,40))] ∧
    course .request decided (some {term .cumulative with affected:=8}) []=[(.offset,(15,25))] ∧
    settle .request .after t (day 6) (day 6) [] none (proveLoss 40)
      (some (Cap.Trials.law 20)) pair [payIn 8 8 3 17]=[(.offset,(0,18))] ∧
    settle .request .before t (day 6) (day 6) [] none (proveLoss 40)
      (some (Cap.Trials.law 20)) pair [payIn 8 8 3 17]=[(.offset,(0,3))] ∧
    settle .request .after t (day 6) (day 6) [] none (proveLoss 40)
      (some (Cap.Trials.law 20)) {pair with harmEvent:=18} []=[] := by
  repeat' first | apply And.intro | rfl
def only (reading : Coverage) (r : Remedy) (ps : List (Item Delivery) := [])
    (x : Option Source := none) (es : List (Item Action) := []) (v := Lock.request) :=
  petition reading v t (day 6) es (filing 9 .filed r) x (proveLoss 40) pair ps

theorem moneyIsNotJudgment :
    legalChoice .received .recovery t (day 6) [firstDemand] (filing 9 .filed .damages)
      (some stated) (proveLoss 40) pair [payIn 8 8 3 15] = [(.chooseLoss,40)] ∧
    only .received .damages [payIn 8 8 3 15] (some stated) [firstDemand] .recovery = [] ∧
    only .received .damages [payIn 8 8 3 1] (some stated) [] .recovery = [] ∧
    only .received .penalty [payIn 8 9 3 40] (some stated) [other] .recovery = [] ∧
    only .received .penalty [payIn 8 8 3 1] (some stated) [] .recovery = [(.choosePenalty,14)] ∧
    only .received .damages [payIn 8 18 3 1] (some stated) [] .recovery = [(.chooseLoss,40)] ∧
    only .received .damages [payIn 8 8 3 15] (some (term .cumulative)) = [(.cumulative,40)] := by
  repeat' first | apply And.intro | rfl

theorem requested :
    only .accrued .penalty = [(.offset,15)] ∧
    only .accrued .damages = [(.offset,25)] ∧
    only .received .damages = [(.offset,40)] ∧
    only .accrued .damages [payIn 8 8 3 5] = [(.offset,25)] ∧
    only .received .damages [payIn 8 8 3 5] = [(.offset,35)] ∧
    only .received .damages [payIn 8 8 3 15] none [firstDemand] = [(.offset,25)] ∧
    only .accrued .damages [payIn 8 8 3 15] none [firstDemand] = [(.offset,25)] ∧
    only .received .penalty [payIn 8 9 3 40] none [other] = [(.offset,0)] ∧
    only .received .damages [payIn 8 8 3 15] (some stated) [firstDemand] = [] ∧
    only .received .damages [] (some stated) [firstDemand] .recovery = [(.chooseLoss,40)] ∧
    only .received .damages [] (some stated) [filing 2 .collected .penalty] .recovery = [] ∧
    only .received .damages [payIn 9 8 3 5] = [] ∧
    only .received .damages [] (some (term .exclusive)) = [] ∧
    only .received .damages [] (some (term .cumulative)) = [(.cumulative,40)] ∧
    petition .received .request t (day 6) [] (filing 9 .intention .damages)
      none (proveLoss 40) pair [] = [] := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Selection.Trials
