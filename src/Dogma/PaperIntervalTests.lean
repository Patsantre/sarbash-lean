import Dogma.PaperInterval
import Dogma.PaperScopeTests
import Dogma.DocumentLossTests

set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Portion.Period.Tests
open Trial Examples

def traceAt (a : Tender) (q : Request) (u : Moment) (i : Nat) :=
  (past a q Receipt.Trials.a .general).map fun z =>
    let c := book a z ⟨5,2⟩
    (Delay.openAt c i u, Delay.creditor c i u, Delay.lateDebt c i u)

theorem fromRefusal :
    traceAt (free 4) req ⟨5,2⟩ 60=some (true,false,false) ∧
    traceAt (free 4) req ⟨5,3⟩ 59=some (false,false,false) ∧
    traceAt (free 4) req ⟨5,3⟩ 60=some (true,true,false) ∧
    traceAt (free 4) req ⟨9,3⟩ 99=some (true,true,false) ∧
    traceAt (free 4) req ⟨9,3⟩ 100=some (false,false,false) ∧
    traceAt (free 4) req ⟨9,4⟩ 60=some (true,false,true) ∧
    traceAt (paid 60) (lateReply ⟨9,4⟩) ⟨9,3⟩ 60=some (true,true,false) ∧
    traceAt (paid 60) (lateReply ⟨9,4⟩) ⟨9,4⟩ 60=some (true,false,true) ∧
    traceAt (paid 60) (lateReply ⟨9,4⟩ 41) ⟨9,5⟩ 60=some (true,true,false) ∧
    traceAt (paid 60) req ⟨9,6⟩ 60=some (true,false,true) := by
  repeat' first | apply And.intro | rfl

def refusedDoc (can : Bool) (what : Receipt.Action) : Request :=
  {req with paper:=some ⟨6,7,10,20,⟨4,0⟩⟩, available:=can,denial:=some {refusalOfPaper with act:=what}}
def canDelay (a : Tender) (q : Request) :=
  ((past a q Receipt.Trials.a .general).isSome,
   (past a q Receipt.Trials.a .special).isSome,
   Receipt.hold (Portion.checked a q) Receipt.Trials.a)

theorem kinds :
    canDelay (paid 60) req=(true,true,some 40) ∧
    canDelay (paid 60) (refusedDoc true .handBack)=(true,true,some 40) ∧
    canDelay (paid 60) (refusedDoc false .explain)=(true,true,some 40) ∧
    canDelay (paid 60) (refusedDoc true .explain)=(false,false,none) ∧
    canDelay (paid 60) (refusedDoc false .handBack)=(false,false,none) ∧
    canDelay {paid 60 with ready:=false} req=(false,true,none) ∧
    canDelay {paid 60 with offer:={scheduled.offer with received:=true}} req=(false,false,none) ∧
    canDelay {paid 60 with offer:={scheduled.offer with place:=2}} req=(false,false,none) ∧
    canDelay {paid 60 with correctTime:=false} req=(false,false,none) := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Cooperate.Portion.Period.Tests
