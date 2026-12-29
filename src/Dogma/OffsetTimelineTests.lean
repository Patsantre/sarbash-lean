import Dogma.OffsetTimelineAccount
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Dogma.Plural.Against.Timeline.Tests
open Passive
open Against.Trials (work hired priorFee cut change demandCase ended)
open ShareBack.Pair (wire)

def query (a : Case) (es : List Step := []) (t : Moment := ⟨3,4⟩) : Inquiry :=
  {work:=hired,a:=a,rule:=.author,loanLimit:=none,es:=es,t:=t}

def funds (q : Inquiry) :=
  (run q).map fun z => (z.debt.due,z.works.openAmount,z.extinguished,z.paidOnLoan,
    z.paidOnWork,z.debt.excess,z.works.extra)

def loan (i n : Nat) (p := 10) := {wire 5 p 20 n with time:=⟨3,i⟩}
def fee (i n : Nat) := {priorFee n with time:=⟨3,i⟩}
def byParty (es : List Step) (s : Speaker := .borrower) := funds (query (work 1200 s) es)

theorem twoWays :
    byParty ShareBack.Trials.paid=some (0,1200,0,1200,0,0,0) ∧
    byParty []=some (0,0,1200,0,0,0,0) ∧ byParty [] .lender=byParty [] ∧
    funds (query (work 1200) [] ⟨3,1⟩)=some (1200,1200,0,0,0,0,0) ∧
    funds (query (work 1200) [] ⟨3,2⟩)=some (1200,1200,0,0,0,0,0) ∧
    funds (query (work 1200) [] cut)=byParty [] ∧
    byParty [loan 2 400]=some (0,400,800,400,0,0,0) ∧
    byParty [loan 2 400] .lender=byParty [loan 2 400] ∧
    byParty [loan 2 400 11]=byParty [loan 2 400] ∧
    byParty [loan 3 400]=none ∧ byParty [loan 4 400]=some (0,0,1200,400,0,400,0) ∧
    byParty [loan 3 400] .lender=none ∧ byParty [loan 4 400] .lender=byParty [loan 4 400] ∧
    byParty [loan 5 400]=byParty [] ∧
    byParty [fee 2 400]=some (400,0,800,0,400,0,0) ∧
    byParty [fee 2 400] .lender=byParty [fee 2 400] ∧
    byParty [fee 3 400]=none ∧ byParty [fee 4 400]=some (0,0,1200,0,400,0,400) ∧
    byParty [fee 3 400] .lender=none ∧ byParty [fee 4 400] .lender=byParty [fee 4 400] ∧
    byParty [fee 2 400,loan 4 400 11]=some (0,0,800,400,400,0,0) := by
  repeat' first | apply And.intro | rfl

def motion (atTime : Option Moment) (statement := work 1200) :=
  change statement {statement.said.what with received:=atTime}
def expired (p : Speaker) := query (demandCase p ended)

theorem gates :
    funds (query (motion none))=some (1200,1200,0,0,0,0,0) ∧
    funds (query (motion (some ⟨3,0⟩)))=none ∧
    funds (query (motion (some ⟨3,5⟩)))=funds (query (motion none)) ∧
    funds (expired .borrower)=funds (query (motion none)) ∧
    funds (expired .lender)=byParty [] ∧
    funds {expired .lender with rule:=.both}=funds (query (motion none)) ∧
    funds (query {work 1200 with bars:=[.agreement]})=funds (query (motion none)) ∧
    funds (query (change (work 1200) {(work 1200).said.what with fromParty:=11}))=funds (query (motion none)) ∧
    funds (query (change (work 1200) {(work 1200).said.what with amount:=800}))=some (400,400,800,0,0,0,0) ∧
    byParty [loan 2 400,fee 2 400]=none ∧
    byParty [{loan 2 400 with uid:=8}]=none ∧ byParty [{loan 2 400 with uid:=4}]=none ∧
    byParty [{loan 2 400 with deal:=77}]=byParty [] ∧
    byParty [loan 2 400 19]=byParty [] ∧
    funds {query (work 1200) with work:={hired with accepted:=.unknown}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Against.Timeline.Tests
