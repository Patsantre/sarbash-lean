import Dogma.VenueParts
import Dogma.PartialPriceTests
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 22000
namespace Dogma.Injury.Price.Market
namespace Trial
open Redress.Fault.Trials (day)
open Partial.Tests (two)
def oldTown := Venue.carrier (some 11)
def alternative := {oldTown with claim:={oldTown.claim with basis:=.unilateral}}
def town := {alternative with pointers:={otherTransaction:=some 7}}
def home := {town with creditorHomeAtBirth:=.company 31}
def item : Need := ⟨7,9,1⟩
def offer (p d n : Nat) : Quote := ⟨7,p,9,d,n,⟨d,0⟩⟩
def prices := [offer 7 5 12,offer 11 5 9,offer 21 5 17,offer 7 9 18,offer 11 9 21]
def filing : Case := ⟨town,none,none,some (day 5),none,false,none⟩
def decision := {filing with concluded:=some (day 9),grounds:=true}
def read (v c) := joint v .freeze .paragraph c (day 10) item prices
theorem branches :
    Venue.answers .explanation .all false town=[7] ∧ Venue.place town=[11] ∧
    assess .explanation .freeze .paragraph filing (day 10) item prices=
      [(⟨.filed,11,5⟩,.priced 9 9)] ∧
    read .quotation filing=[(⟨.filed,11,5⟩,.priced 9 9)] ∧
    read .explanation filing=[(⟨.filed,7,5⟩,.priced 12 12)] ∧
    read .explanation {filing with venue:=home}=read .explanation filing ∧
    read .explanation {filing with venue:=alternative}=read .quotation filing ∧
    read .explanation decision=[(⟨.filed,7,5⟩,.priced 12 12),(⟨.adjudged,7,9⟩,.priced 18 18)] ∧
    read .quotation decision=[(⟨.filed,11,5⟩,.priced 9 9),(⟨.adjudged,11,9⟩,.priced 21 21)] := by
  repeat' first | apply And.intro | rfl
theorem missing :
    joint .explanation .freeze .paragraph filing (day 10) item [offer 11 5 9]=
      [(⟨.filed,7,5⟩,.noQuote)] ∧
    joint .explanation .freeze .paragraph filing (day 10) item (offer 7 5 9::prices)=
      [(⟨.filed,7,5⟩,.inconsistent)] ∧
    read .explanation {filing with venue:=Venue.carrier none}=[] := by
  repeat' first | apply And.intro | rfl

def partialFile := {two with
  town:=town,link:={two.link with initial:=town.claim},
  quotes:=[Trials.q 7 5 5,Trials.q 11 5 10,Trials.q 7 6 6,Trials.q 11 6 8]}
def review (u : Venue.Voice) (f : Partial.File) :=
  (assessParts u f).map (fun z => (z.1,z.2.1.1.place,z.2.2.1.place,z.2.2.2))
theorem amounts :
    review .explanation partialFile=[(2,7,7,.priced 6 6)] ∧
    review .quote partialFile=[(1,11,11,.priced 8 16)] ∧
    review .explanation {partialFile with link:=two.link}=[] ∧
    review .explanation {partialFile with quotes:=[Trials.q 7 5 5,Trials.q 11 6 8]}=
      [(2,7,7,.noQuote)] := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Injury.Price.Market
