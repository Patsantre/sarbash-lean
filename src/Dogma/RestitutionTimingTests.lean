import Dogma.RestitutionTiming
import Dogma.Substitute
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.One.History
open Priority

namespace Trial
def accord (o : Object) :=
  {pact with what:={pact.what with accord:={agreement with exchange:=o}}}
def delivery (o : Object) (u : Moment) :=
  {inLieu with time:=u,what:={inLieu.what with object:=o}}
def answers (o : Object) (u : Moment) :=
  let a := accord o
  let y := delivery o u
  (settle Gain.right gap a y u,Substitute.ends (Gain.restore Gain.right) (asEpisode a y) u,
    consider Gain.right gap a (some y) u)
def check (q:=gap) (a:=pact) (y:=inLieu) :=
  consider Gain.right q a (some y) ⟨5,1⟩

theorem sameTest :
    answers (.service 3) ⟨5,1⟩=(some 6,false,.otherProperty) ∧
    answers (.right 3) ⟨5,1⟩=(some 6,false,.otherProperty) ∧
    answers (.thing 3) ⟨2,1⟩=(some 0,true,.ended ⟨2,1⟩) ∧
    answers (.money 2) ⟨2,1⟩=(some 0,true,.ended ⟨2,1⟩) ∧
    answers (.thing 3) ⟨5,1⟩=(some 0,true,.ended ⟨5,1⟩) ∧
    answers (.thing 3) ⟨2,0⟩=(none,false,.malformed) := by decide

theorem limits :
    consider Gain.right gap pact none ⟨6,1⟩=.noTransfer ∧
    consider Gain.right gap pact (some inLieu) ⟨5,0⟩=.noTransfer ∧
    check=.ended ⟨5,1⟩ ∧
    check {gap with specific:=.unknown}=.otherRule ∧
    check {gap with otherLaw:=.excluded}=.otherRule ∧
    check gap {pact with what:={pact.what with accord:={agreement with harmsOthers:=true}}}
      =.protectedInterest ∧
    check gap {pact with what:={pact.what with accord:={agreement with harmsPublic:=true}}}
      =.protectedInterest ∧
    check gap pact {inLieu with uid:=pact.uid}=.malformed ∧
    check gap pact {inLieu with uid:=Gain.right.uid}=.malformed ∧
    check gap pact {inLieu with what:={inLieu.what with object:=.service 3}}=.different ∧
    check gap pact {inLieu with what:={inLieu.what with recipient:=21}}=.different := by decide
end Trial

end Dogma.One.History
