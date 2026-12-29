import Dogma.SeriesResolutionTests
import Dogma.SeriesEveryTrials
import Dogma.SeriesProvenance
set_option autoImplicit false
set_option maxRecDepth 43000
set_option maxHeartbeats 26000000
namespace Dogma.Repeat.Common.Series.Dates.Calendar.Trial
open Life Life.Ledger Revision Integrated Comparison Pair.Trials Series.Tests Dates.Tests
open Slice.Resolution.Checks

def noCash := long {history 1 [tick 4 (.paid 4 1 2 1)] [] with documents:=[⟨110,⟨4,2,1,4,2,1⟩⟩]}

def priced (n : Day) (p : Path) (v : ElectionRule := .recorded)
    (r : FilingReview.Reading := .filing1239) : Input :=
  let o : ProposalCheck.Offer := ⟨4,.excess,p⟩
  let f := {book v with plan:={route.plan with election:=v,trigger:=r}}
  if n=0 then ⟨noCash,f,[],1⟩
  else ⟨{noCash with base:={noCash.base with offers:=[o]}},f,[⟨o,n⟩],1⟩

def sight (i : Input) (d : Day) :=
  (Calendar.choices i d).map fun (y : Series.Version) =>
    y.course.map fun x => (x.row.result,x.history.actual.paid,x.history.actual.proposed)

def earlyProposal (k : Nat) : Input :=
  let i := long (history 1 [{tick 4 (.paid 4 1 2 1) with day:=3}] [])
  let st := i.base.story
  let l := st.raw.events.map fun e => if e.id==3 then tick 3 (.paid 2 1 2 2) else e
  let o : ProposalCheck.Offer := ⟨k,.excess,.refund⟩
  let m := {st with raw:={st.raw with events:=l}}
  ⟨{i with base:={i.base with story:=m,offers:=[o]}},agenda [4],[⟨o,1⟩],3⟩

def check302 (i : Input) (m : Scope := .costsOnly) :=
  classify ⟨i,m,Slice.Trial.plain,.any,none⟩

theorem declared :
    sight (priced 0 .repeatRegress) 2=[[(.unchosen,0,[])]] ∧
    sight (priced 2 .repeatRegress) 1=[[(.unchosen,0,[])]] ∧
    sight (priced 2 .repeatRegress) 2=[[(.due 2 1 1 1,0,[.repeatRegress])]] ∧
    sight (priced 3 .repeatRegress) 2=[[(.unchosen,0,[])]] ∧
    sight (priced 3 .repeatRegress) 3=[[(.due 2 1 1 1,0,[.repeatRegress])]] ∧
    sight (priced 2 .repeatRegress .paymentsOnly) 2=[[(.unchosen,0,[.repeatRegress])]] ∧
    sight (priced 2 .repeatRegress .recorded .receipt1238) 2=[[(.pending,0,[.repeatRegress])]] :=
  by repeat' first | apply And.intro | rfl

theorem interval :
    probe (priced 2 .refund .whenSilent)=(0,1) ∧
    probe (priced 3 .refund .whenSilent)=(2,2) ∧
    check302 (priced 2 .repeatRegress)=.accepted 1 1 ∧
    check302 (priced 2 .repeatRegress .paymentsOnly)=.accepted 1 1 ∧
    check302 (priced 2 .repeatRegress .recorded .receipt1238)=.accepted 1 1 ∧
    check302 (earlyProposal 3)=.source ∧
    check302 (earlyProposal 3) .everySource=.accepted 1 1 ∧
    check302 (earlyProposal 4) .everySource=.dates ∧
    dates (earlyProposal 3)=[3] := by repeat' first | apply And.intro | rfl

def bothPaid : Input :=
  ⟨twoCosts,{agenda [4,5] .each with plan:={route.plan with election:=.paymentsOnly}},[],1⟩

theorem receipts :
    check302 bothPaid=.accepted 1 2 ∧
    sight bothPaid 1=[[(.refund,1,[]),(.due 2 1 1 1,1,[])]] := by
  exact ⟨rfl,rfl⟩
end Dogma.Repeat.Common.Series.Dates.Calendar.Trial
