import Dogma.TenderReview
import Dogma.OwnDeliveryTenderTests
set_option autoImplicit false
namespace Dogma.Cession.OwnDelivery.Tender.Later.Examples
open Redress
open Mail.Trials (changeOf inbox letter)
def cash : Object := .money 1
def move : Move := ⟨41,17,31,2,3,6,⟨1,1⟩⟩
def notice := letter move 3 2 1
def right : Right :=
  ⟨⟨31,17,27,.agreement,2,3,.doAct,cash,10⟩,.ordinary,⟨⟨2,0⟩,none,none⟩⟩
def failAt : Moment := ⟨4,5⟩
def asOf : Moment := ⟨8,1⟩
def debt (n : Nat) : Bond := {right.b with creditor := 6, units := n}
def event (w : Moment) (n : Nat) : Quality.Event := ⟨⟨73,17,w,⟨31,2,6,cash,n⟩⟩,10,false⟩
def pay (p : Nat) (n := 4) (u := 72) (k := 6) : Item Mail.Action :=
  ⟨u,17,⟨4,p⟩,.pay ⟨31,2,k,cash,n⟩⟩
def book (e : Quality.Event) (xs : List (Item Mail.Action)) (who := 6) : OwnDelivery.File :=
  ⟨right,inbox [notice],changeOf move 10 :: xs,⟨move,failAt,⟨4,7⟩,true,true,true⟩,54,
   ⟨31,17,who,2,failAt,some ⟨4,7⟩,.refusal e true⟩,cash,[⟨.term,10⟩]⟩
def issue (n : Nat) : Cooperate.Receiver.Matter := ⟨54,debt n,0,failAt⟩
def evidence (n : Nat) (measure := Evidence.unknown) (closed : Option Moment := some ⟨7,1⟩) :
    Cooperate.Receiver.File :=
  ⟨issue n,⟨issue n,6,.fault,⟨⟨failAt,.yes⟩,⟨failAt,measure⟩⟩,none⟩,[],some ⟨4,6⟩,closed⟩
def harm : Loss := ⟨91,17,31,2,6,⟨4,6⟩,true,1,7⟩
def estimate (n : Nat) (l := harm) : Estimate := ⟨issue n,l,⟨6,2⟩⟩
def compensation : Bond := ⟨91,17,31,.derived 31,6,2,.doAct,cash,7⟩
def answer (n : Nat) (k := Evidence.yes) (z : Option Bond := some compensation) : Answer :=
  ⟨some (debt n),true,some (6,2,k),z⟩

def both (u : Nat) (w := Moment.mk 4 8) :=
  book (event ⟨4,4⟩ 6) [pay 3,{pay 8 6 u with time := w}]

def outOfOrder := book (event ⟨4,4⟩ 6) [pay 3,pay 9 3 74,pay 8 3 75]

def laterMove : Move := ⟨42,17,31,2,6,7,⟨5,1⟩⟩
def impossibleLater :=
  book (event ⟨4,4⟩ 6) [pay 3,changeOf {laterMove with old := 3} 6]

def costs := some (estimate 6)
def result (f : File) (t := asOf) :=
  (together f t (evidence 6) costs).map fun r =>
    (r.1.performance,r.1.damages,r.2.current.b,r.2.toHolder)

theorem closed :
    result (both 74) = some (some (debt 6),some compensation,debt 0,10) ∧
    result (book (event ⟨4,4⟩ 6) [pay 3,pay 8 2 74]) =
      some (some (debt 6),some compensation,debt 4,6) ∧
    fileAt (both 72) asOf (evidence 6) costs = (some (answer 6),none) ∧
    result (both 72) = none ∧ result (both 73) = none ∧
    result outOfOrder = none ∧ result impossibleLater = none := by
  repeat' first | apply And.intro | rfl

theorem later :
    result (both 72 ⟨8,2⟩) = some (some (debt 6),some compensation,debt 6,4) ∧
    result (both 72 ⟨8,2⟩) ⟨8,2⟩ = none ∧
    result (both 74 ⟨8,2⟩) ⟨8,2⟩ = some (some (debt 6),some compensation,debt 0,10) ∧
    result (book (event ⟨4,2⟩ 6) [pay 3]) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.OwnDelivery.Tender.Later.Examples
