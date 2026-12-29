import Dogma.OffsetIsolation
import Dogma.OffsetRecourseTests
set_option autoImplicit false
set_option maxHeartbeats 5700000
namespace Dogma.Plural.Against.Timeline.Tests
open Passive
open Against.Trials (work)

def laterLoan (s : Speaker) (law own : Bool) : Inquiry :=
  {query {work 1200 s with term:=.on ⟨3,4⟩} with loanLaw:=law,canPrepay:=own}

def laterPrice (s : Speaker) (law own : Bool) : Inquiry :=
  let a := work 1200 s
  {query {a with price:={a.price with term:=.on ⟨3,4⟩,permittedEarly:=law}} with canPrepay:=own}

def expires (q) := (run q).map AccountPair.extinguished

theorem permissions :
    expires (laterLoan .borrower true false)=some 0 ∧
    expires (laterLoan .borrower false true)=some 1200 ∧
    expires (laterLoan .lender true false)=some 1200 ∧
    expires (laterLoan .lender false true)=some 0 ∧
    expires (laterPrice .borrower true false)=some 1200 ∧
    expires (laterPrice .borrower false true)=some 0 ∧
    expires (laterPrice .lender true false)=some 0 ∧
    expires (laterPrice .lender false true)=some 1200 ∧
    expires {laterLoan .lender false true with a:={work 1200 .lender with term:=.on ⟨3,3⟩}}=some 1200 ∧
    redistribution (laterPrice .lender true false) .yes .ordinary=none ∧
    redistribution (laterLoan .borrower false true) .yes .ordinary=distribute [] := by
  repeat' first | apply And.intro | rfl

def symmetrical (q : Inquiry) :=
  (Offset.Hearing.verdict {policy q with mature:=.symmetric} (hearing q ⟨1,1⟩) q.t).allows true

theorem contrast :
    symmetrical (laterLoan .borrower true false)=true ∧
    symmetrical (laterLoan .lender true false)=true ∧
    expires (laterLoan .borrower true false)=some 0 ∧
    expires (laterLoan .lender true false)=some 1200 ∧
    symmetrical (laterPrice .lender true false)=true ∧
    symmetrical (laterLoan .borrower false true)=false ∧
    symmetrical (laterPrice .lender false true)=false ∧
    symmetrical (laterPrice .borrower true false)=true := by
  repeat' first | apply And.intro | rfl

def other := {loan 3 400 with deal:=77}
def byTwo (es : List Step) := funds (query (work 1200) es ⟨3,2⟩)
def mixed (s : Speaker) :=
  funds (query (work 1200 s)
    [loan 1 150,fee 2 325,{loan 4 200 with uid:=69},{fee 5 50 with uid:=70}] ⟨3,5⟩)

theorem dates :
    byTwo [other]=some (1200,1200,0,0,0,0,0) ∧
    byTwo [loan 3 400]=byTwo [] ∧ byTwo [fee 3 400]=byTwo [] ∧
    byParty [other]=byParty [] ∧ byParty [loan 3 400 19]=byParty [] ∧
    byParty [loan 3 400]=none ∧ byParty [fee 3 400]=none ∧
    byParty [loan 1 150]=some (0,150,1050,150,0,0,0) ∧
    byParty [loan 1 150,other,{loan 4 200 with uid:=69}]=some (0,150,1050,350,0,200,0) ∧
    byParty [loan 1 150,loan 4 200]=none ∧
    byParty [loan 1 150,{loan 4 200 with uid:=69},fee 2 325]=none ∧
    mixed .borrower=some (0,0,875,350,375,25,50) ∧ mixed .lender=mixed .borrower := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Against.Timeline.Tests
