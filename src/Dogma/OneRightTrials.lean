import Dogma.OneRightOrigin
import Dogma.RetainedRightTests
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace Dogma.Backing.Return.RetainedRight.Common.Trials
open Dogma.Backing.Return.RetainedRight.Tests
open Dogma.Backing.Return.Tests (transfer asOf)

def shared : File :=
  let r := file right [accept takeRight,accept (transfer 8 10 20 11 2 1 right),
    accept (refund 10)] 20
  {r with first:={r.first with property:=none}, second:={Tests.side {price with object:=right} 34 60 with property:=none}}

def pairs (s : Evidence) (f : File) := (together .relative s f).map fun (a,b) =>
  (a.applies,b.applies,a.cover,b.cover)

def separateLink := {shared with second:={shared.second with related:=some false}}
def clash := {shared with first:={shared.first with property:=some true}, second:={shared.second with property:=some false}}

theorem fourOrTwo :
    pairs .no shared = [(true,true,rest 20,rest 11),(true,false,rest 20,.absent),
      (false,true,.absent,rest 11),(false,false,.absent,.absent)] ∧
    pairs .unknown shared=pairs .no shared ∧
    pairs .yes shared=[(true,true,rest 20,rest 11),(false,false,.absent,.absent)] ∧
    pairs .yes clash=[] ∧ pairs .no clash=[(true,false,rest 20,.absent)] ∧
    pairs .conflict shared=[] ∧
    pairs .yes separateLink=[(true,false,rest 20,.absent),(false,false,.absent,.absent)] := by
  repeat' first | apply And.intro | rfl

def base := file right [accept takeRight,accept payment,accept moneyBack] 20
def eleven : Report := ⟨right,30,11,⟨7,10,20,.restitution,19,19,by decide⟩,true,rest 19⟩
def lack := {base with second:={base.second with inKind:=none}}
def later : Entry := ⟨refund 11,some ⟨10,7,601,.unknown⟩⟩
def cut := {base with cut:=⟨6,0⟩}
def debtAt (f : File) := (provisional .relative .no f true).map fun r => r.debt.balance

theorem partialRead :
    together .relative .no base=[(inHand,counter)] ∧
    together .relative .yes base=[] ∧
    Common.view .relative .no lack=([inHand],[],[]) ∧
    Common.view .relative .no {cut with rows:=cut.rows++[later]}=
      Common.view .relative .no cut ∧
    debtAt (add cut (refund 11))=[30] ∧
    debtAt (add {cut with cut:=⟨6,1⟩} (refund 11))=[19] ∧
    debtAt {base with rows:=base.rows++[later]}=[] := by
  repeat' first | apply And.intro | rfl

def alt : Cession.Right := {held with b:={held.b with
  debtor:=72,deal:=73,source:=451,basis:=.injury,object:=.thing 92}}
def share (r : Cession.Right) : Cession.Share :=
  ⟨certificate r 19,{r with b:={r.b with creditor:=20,units:=11}},601,⟨6,1⟩⟩
def auth : Origin := ⟨Tests.title,takeRight,divisible,initial,33⟩
def run (f : File) (r : Cession.Right) := certify .relative .no auth f r (refund 11) divisible
def stranger : File := {base with first:={base.first with link:={base.first.link with provider:=99}}}

theorem titleOnly :
    shares alt (refund 11) divisible=some (share alt) ∧
    run base held=[(inHand,counter,eleven,counter,share held)] ∧
    run base alt=[] ∧ run base {held with b:={held.b with source:=451}}=[] ∧
    run base {held with b:={held.b with basis:=.injury}}=[] ∧
    run base {held with b:={held.b with debtor:=72}}=[] ∧
    run base {held with b:={held.b with object:=.thing 92}}=[] ∧
    run base {held with terms:={held.terms with due:=⟨12,1⟩}}=[] ∧
    evaluate .relative stranger=[(inHand,counter)] ∧ run stranger held=[] ∧
    run cut held=[] ∧ run (add base (refund 11)) held=[] ∧
    run {base with rows:=[accept payment,accept moneyBack]} held=[] ∧
    certify .relative .no auth base held (refund 11) {}=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Backing.Return.RetainedRight.Common.Trials
