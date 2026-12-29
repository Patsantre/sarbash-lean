import Dogma.AssumedWarrantyViews
import Dogma.GuaranteeClosingTests
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
namespace Dogma.Assumption.Protection.Independent.Trials
open Obligations.DebtAssumption
open Guarantee.End.Accord.Closing.Trial (unbound one two pay atCut)
open Guarantee.End.Accord.Window.Example (part last)

def file (cl : Clause) (k:=11) (former:=2) (when_: Nat:=5) (newParty:=7) : Defence.File :=
  let a := Assumption.Trials.pact .creditorAndIncoming none true cl
  let b := {a with ref:={a.ref with debt:=k,original:=former,incoming:=newParty}}
  {agreement:=b,facts:={Assumption.Trials.gathered b when_ with completeThrough:=⟨31,0⟩},
   debt:={contract:=17,claim:=⟨k,former,1,1,100,true,.ordinary⟩,
          exercise:={maturity:=.fixed ⟨3,3,by decide⟩},time:=⟨0,0⟩,through:=⟨31,0⟩}}

def base : Case := ⟨file .release,unbound,[],.yes,⟨30,0⟩⟩
def given (who:=7) (day:=4) (known:=4) (signer:=3) (id:=5) : Backup.Grant :=
  ⟨id,ref base,signer,1,some [who],⟨day,0⟩,⟨known,0⟩,false⟩
def say (ls : List Backup.Grant) := answer .term {base with permission:=ls}
def now (x : Guarantee.End.Accord.Closing.File) := answer .term {base with letter:=x}
def splitView : Option Views := some ⟨some false,true⟩
def preserved : Option Views := some ⟨some true,true⟩
def endedBoth : Option Views := some ⟨some false,false⟩

theorem distinct :
    Backup.original (dossier base)=.ok ⟨.independentTerms,3,0⟩ ∧
    answer .term base=splitView ∧
    answer .term {base with record:=file .ordinary}=preserved ∧
    say [given]=preserved ∧ say [given 8]=splitView ∧
    say [given 7 4 4 8]=splitView ∧ say [given 7 4 4 3 9]=splitView ∧
    say [given 7 5 5]=preserved ∧ say [given 7 6 6]=splitView ∧
    say [given 7 4 31]=some ⟨none,true⟩ ∧ say [given 7 4 31,given]=preserved := by
  repeat' first | apply And.intro | rfl

theorem terms :
    now (pay unbound [part])=splitView ∧
    now (pay unbound [part,Guarantee.End.Accord.Window.Example.last 1])=endedBoth ∧
    now (atCut unbound 20 9)=splitView ∧ now (atCut unbound 21 0)=endedBoth ∧
    now one=endedBoth ∧ now two=endedBoth ∧
    now (atCut one 14 1)=splitView ∧ now (atCut one 14 2)=endedBoth ∧
    answer .always {base with letter:=one}=splitView ∧
    answer .term {base with letter:=one,permission:=[given]}=endedBoth := by
  repeat' first | apply And.intro | rfl

theorem keys :
    answer .term {base with complete:=.unknown}=none ∧
    answer .term {base with record:=file .release 12}=none ∧
    answer .term {base with record:=file .release 11 6}=none ∧
    answer .term {base with record:=file .release 11 2 2}=none ∧
    answer .term {base with record:=file .release 11 2 5 3}=none ∧
    answer .term {base with seen:=⟨15,0⟩}=none ∧
    say [given 7 4 3]=none ∧
    now (pay unbound [part,part])=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Protection.Independent.Trials
