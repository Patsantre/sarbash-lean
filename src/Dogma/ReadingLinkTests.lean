import Dogma.ReadingPortTests
set_option autoImplicit false
set_option maxHeartbeats 7900000
namespace Dogma.Repeat.Pathway.Cash.Replay.Check
open Life Life.Ledger Mixed Revision Integrated Common
open Pathway.Tests Pilot
def associated (n c : Nat) (p : Option EventId) (who := 2) :=
  let i := ignorant
  let b := i.base.story
  let y := {b.rules with link:=some ⟨n,c,who,p⟩}
  {i with base:={i.base with story:={b with rules:=y}}}

def refCases := [associated 5 2 (some 3),associated 6 5 (some 3),
                 associated 6 2 (some 5),associated 6 2 none 5]

def stoppedBeforeReplay := some [State.stopped 5 .notLinked]

theorem allReferences :
    refCases.map (fun i => (Integrated.evaluate i strict).toOption.isSome)=[true,true,true,true] ∧
    refCases.map (fun i => replayFor i [receive])=
      [stoppedBeforeReplay,stoppedBeforeReplay,stoppedBeforeReplay,oneRow 5 .refund] ∧
    refCases.map (fun i => replayFor i [seven])=
      [oneRow 7 .refund,oneRow 7 .refund,oneRow 7 .refund,oneRow 7 .refund] ∧
    inside (.noticeSent 5 7)=[5] ∧ inside (.coverageDeadline 3 5 7)=[3,5] ∧
    inside (.remedies 5 6 7 false)=[5] ∧ inside (.paid 5 6 7 8)=[] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Dogma.Repeat.Pathway.Cash.Replay.Check
