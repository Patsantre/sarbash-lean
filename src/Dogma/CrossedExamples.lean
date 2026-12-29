import Dogma.CrossedDemand
import Dogma.GiftAllocationTrials
import Dogma.SecondaryReviewFacts
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 26000000
namespace Dogma.Repeat.Crossed
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense)
open GiftProposal.Partition (Line interval quote)
open ReturnBeforeExpense.PaperTotal (unit enabled visible indexed onSource)
open ReturnBeforeExpense (Version table)
namespace Trials
open Inbox.Bases.SecondLook.Trials (build pay packet debit demand back askQ)
def story := [pay 10 2 1 100,pay 20 4 1 40,pay 22 4 1 60]
def wire (n : Nat) := ReimbursementCost.Tests.wire n 40 20 2
def source (m := 40) : ReimbursementCost.Book :=
  ⟨[⟨91,⟨1,31⟩,2,2,m⟩],[],[],[⟨1,wire 40,91,none⟩]⟩
def dual (mark := 22) (payer := 1) (n := 60) (atP := 29) : Dossier :=
  let a := build (story++[pay atP payer 4 n]) [debit atP mark .refund] [demand 40 20 25]
  ⟨{a with base:={a.base with offers:=[⟨20,.excess,.repeatRegress⟩,⟨22,.excess,.refund⟩]}},
    source,packet [],askQ (ids:=[20,22])⟩
def papers (n:=39) (m:=59) : Dossier :=
  let a := build story [] [demand n 20 25,demand m 22 26]
  ⟨{a with base:={a.base with offers:=[⟨20,.excess,.repeatRegress⟩,⟨22,.excess,.repeatRegress⟩]}},
    {source with rows:=[]},packet [],askQ .filing1239 (ids:=[20,22])⟩
def sets (h := 35) (k := 0) : List Split := [⟨20,h,none⟩,⟨22,k,none⟩]
def choice (a := 1025) (b := 1026) (k := 7) : List Split := [⟨20,35,some a⟩,⟨22,k,some b⟩]
def part (n : Nat) (j := 20) : Inbox.Only.Part := ⟨j,2,1,.restitution,n⟩
def after (n : Nat) (j := 20) := {dual with prior:={dual.prior with payouts:=[back n j 40 55]}}
def joint := {dual with question:={dual.question with unit:=.together}}
def unpaid := {dual with book:={dual.book with rows:=[]}}
def single : Dossier := (GiftProposal.Tests.single 65 64 [] .filing1239 true (some 1030)).input.file
def one (n : Nat) : List (List (Option Band)) :=
  [[some ⟨20,2,1,40,⟨n,n⟩⟩,none]]
def mixed (d : Dossier) := bounds d sets
theorem earlier :
    mixed dual=one 5 ∧ mixed (dual 22 1 59)=one 5 ∧
    mixed (dual 22 1 60 51)=one 5 ∧
    mixed (dual 22 1 60 40)=[] ∧
    mixed (dual 22 1 61)=[] ∧ mixed (dual 20)=[] ∧
    mixed (dual 22 2)=[] ∧ mixed joint=[] ∧
    mixed unpaid=[[none,none]] ∧
    mixed (after 4)=one 1 ∧ mixed (after 5)=one 0 ∧
    mixed (after 6)=[] ∧ mixed (after 4 22)=[] := by
  repeat' first | apply And.intro | rfl

theorem noReuse :
    bounds dual (sets 0 35)=[] ∧
    bounds dual [⟨20,35,none⟩]=[] ∧
    bounds dual [⟨20,35,none⟩,⟨22,0,none⟩,⟨20,35,none⟩]=[] ∧
    ask dual sets [part 5] .certain=true ∧
    ask dual sets [part 3,part 2] .certain=true ∧
    ask dual sets [part 3,part 3] .possible=false ∧
    ask dual sets [part 5,part 1 22] .possible=false ∧
    ask dual sets [{part 5 with against:=4}] .possible=false ∧
    ask dual sets [{part 5 with fromDebtor:=4}] .possible=false ∧
    ask (after 5) sets [part 1] .possible=false ∧
    ask (after 6) sets [part 1] .certain=false := by
  repeat' first | apply And.intro | rfl

def both : List (List (Option Band)) :=
  [[some ⟨20,2,1,39,⟨4,5⟩⟩,some ⟨22,2,1,59,⟨52,53⟩⟩]]
theorem twoPapers :
    bounds single [⟨20,60,some 1030⟩]=[[some ⟨20,2,1,64,⟨4,5⟩⟩]] ∧
    bounds papers choice=both ∧ bounds papers choice.reverse=both ∧
    bounds papers (choice 1026 1025)=[] ∧ bounds papers (choice 1025 1025)=[] ∧
    bounds papers (choice 1025 1026 0)=
      [[some ⟨20,2,1,39,⟨4,5⟩⟩,some ⟨22,2,1,59,⟨59,59⟩⟩]] ∧
    ask papers (choice 1025 1026 0) [part 4,part 59 22] .certain=true ∧
    ask papers choice [part 4,part 52 22] .certain=true ∧
    ask papers choice [part 5,part 53 22] .possible=true ∧
    ask papers choice [part 5,part 53 22] .certain=false ∧
    ask papers choice [part 5,part 54 22] .possible=false ∧
    ask papers choice [part 3,part 3,part 51 22] .possible=false ∧
    ask papers choice [part 1,part 3,part 28 22,part 24 22] .certain=true := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Repeat.Crossed
