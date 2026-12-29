import Dogma.DepositOtherCause
import Dogma.ReactionCases
set_option autoImplicit false
namespace Dogma.Deposit.Returned.Reciprocity.Trials
open Deposit.Trials

def home : File :=
  let v := {visit with claim := {Venue.pay with claim := {Venue.pay.claim with units := 120}}}
  promised {proceeds with context := {proceeds.context with visit := v}} (.title 80)
def plain := promised {home with pact:=none} .simple
def cash := tender plain
def posted := act plain 4 7 6 .sent
def refund := disburse plain .buyer
def trail : Tape := [posted,demandAt plain,refund]
def endAt : Moment := ⟨8,3⟩
def work : Exchange.Case :=
  ⟨⟨{property with object:=.work 81,source:=plain.debt.source},plain.debt,true⟩,⟨7,3⟩,[cash.receipt],{}⟩
def cancel := cancellation 20 7 4
def x : Input :=
  ⟨plain,cash,trail,endAt,work,⟨.abandon,cancel⟩,⟨4,5,true⟩,⟨30,8,true⟩,false,true⟩
def paused := {x with choice:=⟨.suspend,cancel⟩}
def dissolved := some (Balance.mk .left 0 false)
def old (s : Sale) := strict plain cash trail endAt s false

theorem reproduce :
    plain.debt.units = 120 ∧ release plain = .simple ∧
    cash = tender home ∧ check plain cash trail endAt = some (.out .buyer) ∧
    Exchange.change work (some x.choice) endAt false = .dissolved ∧
    Exchange.change work (some paused.choice) endAt false = .reserved ∧
    old (contract false (some cancel)) = none ∧
    Application.original plain cash trail endAt (contract false (some cancel)) x.basis x.letter = false ∧
    returned x = dissolved ∧ linked x = true ∧
    returned paused = some ⟨.refunded,120,false⟩ ∧ linked paused = false := by
  repeat' first | apply And.intro | rfl

theorem twoStages :
    returned {x with cut:=⟨8,2⟩} = some ⟨.credited,0,false⟩ ∧
    linked {x with cut:=⟨8,2⟩} = false ∧
    returned {x with basis:={x.basis with sameBasis:=false}} = dissolved ∧
    linked {x with basis:={x.basis with sameBasis:=false}} = false ∧
    linked {x with letter:={x.letter with thisRequest:=false}} = false ∧
    linked {x with letter:={x.letter with arrived:=4}} = false ∧
    linked {x with basis:={x.basis with withdrawal:=5}} = false ∧
    linked {x with basis:={x.basis with refusal:=29}} = false ∧
    linked {x with tape:=[act plain 4 7 2 .sent,demandAt plain,refund]} = false ∧
    linked {x with tape:=[posted,demandAt plain,act plain 55 8 2 (.request 4),refund]} = false := by
  repeat' first | apply And.intro | rfl

theorem gate :
    returned {x with choice:=⟨.abandon,cancellation 20 7 3⟩} = none ∧
    returned {x with choice:=⟨.abandon,cancellation 20 7 3⟩,evident:=true} = dissolved ∧
    returned {x with choice:=⟨.abandon,cancellation 21 7 4⟩} = none ∧
    returned {x with recordsComplete:=false} = none ∧
    returned {x with choice:=⟨.abandon,{cancel with uid:=4}⟩} = none ∧
    returned {x with choice:=⟨.abandon,cancellation 20 7 6⟩} = none ∧
    returned {x with exchange:={work with p:={work.p with interlocked:=false}}} = none ∧
    returned {x with exchange:={work with p:={work.p with
      second:={plain.debt with units:=119}}}} = none ∧
    returned {x with exchange:={work with law:={abandon:={mandatory:=some 119}}}} = none ∧
    returned {x with exchange:={work with xs:=[]}} = none ∧
    returned {x with f:=home} = none := by
  repeat' first | apply And.intro | rfl

theorem facts : Left x ∧ Attributed x :=
  (linked_iff ..).mp rfl
end Dogma.Deposit.Returned.Reciprocity.Trials
