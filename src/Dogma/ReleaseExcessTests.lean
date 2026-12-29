import Dogma.ReleaseExcessLaw
set_option autoImplicit false
namespace Dogma.Redress.Release.Later.Extra
open PlaceRelease (Pact Pattern)
open Chattel (Election)

set_option maxHeartbeats 1600000
namespace Trials
def damages : Wire := ⟨203,55,⟨2,0⟩,⟨.damages,70,11,19,7,7⟩⟩
def penalty : Wire := ⟨204,55,⟨3,0⟩,⟨.penalty,70,11,19,3,3⟩⟩
def hand (promised handed : Nat) (fault : Bool) (r : Evidence) : Accepted.File :=
  ⟨⟨⟨70,55,200,.agreement,11,19,.doAct,.thing 12,promised⟩,⟨1,0⟩,[⟨.term,6⟩]⟩,
    ⟨⟨201,55,⟨1,0⟩,⟨70,11,19,.thing 12,handed⟩⟩,6,true⟩,fault,
    ⟨202,55,⟨1,1⟩,⟨19,70,201,r⟩⟩,[damages,penalty],false⟩
def close : Moment := ⟨3,0⟩
def table : Sheet := two ⟨.usual,.no,3,7⟩
def paper : Declaration := ⟨19,55,70,201,202,⟨1,1⟩,.value⟩
def qualityOnly : Clause :=
  { pact := ⟨.yes,55,70,[⟨false,false,true⟩],3,7⟩
    mode := .election .creditor (some paper)
    reach := .entire }
def broad : Clause := {qualityOnly with shortage := [⟨false,false,true⟩]}
def signed (a : Evidence) := {broad with pact := {broad.pact with existsForParties := a}}

def denied := hand 1 2 true .no
def admitted := hand 1 2 true .yes
def regular : Instruction := ⟨signed .no,[],.no⟩
def extension : Instruction := ⟨signed .yes,[⟨false,false,true⟩],.no⟩

def outcome (v : Accepted.View) (u : Instruction) (f : Accepted.File) (t:=close) :=
  (run v table u f t).map fun e =>
    (e.2.current.tender.act.paidBoth,e.2.current.tender.paymentReleases,
      e.2.current.debt,e.2.current.units)

theorem overFacts :
    (review .acceptance table (regular.clause.policy denied false) denied close).status =
      .malformed ∧
    originalCases .acceptance table regular.clause denied close=[] ∧
    surplus denied=1 ∧
    outcome .acceptance regular denied=[(true,false,.remains,some 1)] ∧
    outcome .qualitySurvives regular denied=[(true,false,.remains,some 1)] ∧
    outcome .quotation regular denied=[(true,false,.noConclusion,none)] ∧
    outcome .acceptance regular (hand 1 1 true .no)=[(true,false,.remains,some 1)] := by
  repeat' first | apply And.intro | rfl

theorem surplusClause :
    outcome .acceptance {extension with surplus:=[]} denied=[(true,false,.remains,some 1)] ∧
    outcome .acceptance extension denied ⟨2,0⟩=[(false,false,.remains,some 1)] ∧
    outcome .acceptance extension denied=[(true,true,.ended,some 0)] ∧
    outcome .acceptance extension {denied with awards:=[damages]}=[(false,false,.remains,some 1)] ∧
    outcome .acceptance extension {denied with awards:=[damages,penalty,penalty]}=[] := by
  repeat' first | apply And.intro | rfl

theorem acceptance :
    outcome .acceptance regular admitted=[] ∧
    outcome .acceptance {regular with onAccount:=.unknown} admitted=[] ∧
    outcome .acceptance {regular with onAccount:=.yes} admitted=[(true,false,.ended,some 0)] ∧
    outcome .qualitySurvives {regular with onAccount:=.yes} admitted=
      [(true,false,.remains,some 1)] ∧
    outcome .acceptance {regular with onAccount:=.yes} denied=[] ∧
    outcome .acceptance regular (hand 1 2 true .unknown)=[] ∧
    outcome .acceptance regular (hand 1 2 false .no)=[] ∧
    outcome .acceptance regular {denied with goods:={denied.goods with received:=false}}=[] := by
  repeat' first | apply And.intro | rfl

def stranger := {penalty with deal:=56}
theorem identity :
    outcome .acceptance extension {denied with awards:=[damages,stranger]}=
      [(false,false,.remains,some 1)] ∧
    outcome .acceptance regular {denied with otherGround:=true}=[] ∧
    outcome .acceptance regular (hand 0 2 true .no)=[] := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Redress.Release.Later.Extra
