import Dogma.OwnDeliveryTenderProof
import Dogma.OwnDeliveryTests

set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 3500000
namespace Dogma.Cession.OwnDelivery.Tender.Tests
open Redress
open Mail.Trials (inbox letter changeOf)


def t2 : Moment := ⟨2,1⟩
def t4 : Moment := ⟨4,1⟩
def t5 : Moment := ⟨5,1⟩
def cut : Moment := ⟨8,1⟩
def goods : Object := .thing 81
def rub : Object := .money 1
def sourceRight (o : Object) : Right :=
  ⟨⟨31,17,27,.agreement,2,3,.doAct,o,12⟩,.ordinary,⟨⟨3,1⟩,none,none⟩⟩
def change1 : Move := ⟨41,17,31,2,3,6,t2⟩
def change2 : Move := ⟨42,17,31,2,6,7,⟨6,1⟩⟩
def pass1 := changeOf change1 12
def note := letter change1 3 4 1
def act : Defence.Failure.Act := ⟨change1,t5,⟨5,5⟩,true,true,true⟩
def attempt (n : Nat) (u := 73) (d := t5) : Quality.Event :=
  ⟨⟨u,17,d,⟨31,2,6,goods,n⟩⟩,10,false⟩
def obs (r : DefaultTime.Conduct) : DefaultTime.Block := ⟨31,17,6,2,t5,some ⟨5,5⟩,r⟩
def refusal (e : Quality.Event) : OwnDelivery.File :=
  ⟨sourceRight goods,inbox [note],[pass1],act,54,obs (.refusal e true),goods,[⟨.term,10⟩]⟩
def f := refusal (attempt 12)
def omission (o : Object) : OwnDelivery.File :=
  {f with initial := sourceRight o, object := o, event := obs (.omission .terms true)}
def owed (o : Object) (n := 12) : Bond := {(sourceRight o).b with creditor := 6, units := n}
def subject (o : Object) (n := 12) : Cooperate.Receiver.Matter := ⟨54,owed o n,0,t5⟩
def proofAt (e : Evidence) (c : Option Moment := some ⟨7,1⟩) : Cooperate.Defence :=
  ⟨⟨⟨6,1⟩,e⟩,[],c⟩
def dossier (o : Object) (n := 12) : Record := ⟨subject o n,proofAt .no⟩
def loss : Loss := ⟨91,17,31,2,6,⟨5,2⟩,true,1,7⟩
def size (o : Object) (n := 12) (x := loss) : Estimate := ⟨subject o n,x,⟨6,2⟩⟩
def owedLoss : Bond := ⟨91,17,31,.derived 31,6,2,.doAct,rub,7⟩
def full (o : Object) (n := 12) : Answer := ⟨some (owed o n),true,some (6,2,.yes),some owedLoss⟩
def noGround (o : Object) (n := 12) : Answer := ⟨some (owed o n),false,none,none⟩
def withoutSum (k : Evidence) : Answer := ⟨some (owed goods),true,some (6,2,k),none⟩
def solve (g : OwnDelivery.File) (n := 12) :=
  evaluate g cut (dossier g.object n) (some (size g.object n))
def given := (attempt 6 72 ⟨4,3⟩).act
def book (a : Item Delivery) : Item Mail.Action := ⟨a.uid,a.deal,a.time,.pay a.what⟩
def part (e : Quality.Event) : OwnDelivery.File :=
  {refusal e with trail := [pass1,book given]}
def correct := attempt 6
def duplicate : Quality.Event := ⟨given,10,false⟩
def evidence6 : Cooperate.Receiver.File :=
  let info : Cooperate.Receiver.Statement :=
    ⟨subject goods 6,6,.fault,⟨⟨t5,.yes⟩,⟨t5,.unknown⟩⟩,none⟩
  ⟨subject goods 6,info,[],some ⟨5,3⟩,some ⟨7,1⟩⟩

def inspectOffer (g : OwnDelivery.File) (n := 6) :=
  decideCase g cut (dossier goods n) (some (size goods n))
def sec (e : Quality.Event) := inspectOffer (part e)
def raw (e : Quality.Event) := filing (part e) cut evidence6 (some (size goods 6))
def openResult : Result := ⟨some (owed goods 6),none⟩
def closedResult : Result := ⟨some (owed goods 6),some (full goods 6)⟩
def early := attempt 6 73 ⟨4,2⟩
def timely := attempt 6 73 ⟨4,4⟩

theorem sameFile :
    solve (part early) 6=full goods 6 ∧ solve (part duplicate) 6=full goods 6 ∧
    (beforeOffer (part early) early).map (·.current.b.units)=some 12 ∧
    (beforeOffer (part timely) timely).map (·.current.b.units)=some 6 ∧
    sec early=openResult ∧ sec correct=closedResult ∧ sec timely=closedResult ∧
    raw early=none ∧ raw correct=some (full goods 6) ∧ raw timely=some (full goods 6) := by
  repeat' first | apply And.intro | rfl

theorem identity :
    sec duplicate=openResult ∧ sec (attempt 6 72)=openResult ∧
    sec (attempt 6 79 ⟨4,3⟩)=openResult ∧
    sec (attempt 6 41)=openResult ∧ sec (attempt 6 79 ⟨5,2⟩)=openResult ∧
    raw duplicate=none ∧ raw (attempt 6 72)=none ∧
    sec (attempt 5)=⟨some (owed goods 6),some (noGround goods 6)⟩ := by
  repeat' first | apply And.intro | rfl

def notYet := refusal (attempt 12 73 ⟨1,1⟩)
def future := book (attempt 1 73 ⟨9,1⟩).act
theorem parties :
    solve notYet=full goods ∧ inspectOffer notYet 12=⟨some (owed goods),none⟩ ∧
    inspectOffer (omission goods) 12=⟨some (owed goods),some (full goods)⟩ ∧
    inspectOffer {(part correct) with trail:=[pass1,book given,future]}=closedResult ∧
    sec {correct with act:={correct.act with what:={correct.act.what with recipient:=3}}}=
      ⟨some (owed goods 6),some (noGround goods 6)⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.OwnDelivery.Tender.Tests
