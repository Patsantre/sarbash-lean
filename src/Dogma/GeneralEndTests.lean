import Dogma.GeneralEndChoice
import Dogma.EndProtectedTests
import Dogma.WindupReachTests
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
namespace Dogma.Personal.End.General.Tests
open Other.Tests (q b suit t pardon replacement)
open Other.Original.Probe (cover another free)
open Stop.Circuit.Tests (applyNow letter)

def byDoc (d : Other.Document) (x := b) :=
  evaluate cover {} [suit] (.discharge x t (.previous d))

theorem extinguished :
    byDoc (.setoff applyNow)=some (0,0) ∧
    byDoc (.setoff (Stop.Circuit.Tests.letter t 1 69).loans)=none ∧
    byDoc (.instead replacement)=some (0,0) ∧
    byDoc (.instead {replacement with reached:=false})=none ∧
    byDoc (.pardon pardon [])=some (0,0) ∧
    byDoc (.pardon {pardon with remission:=69} [])=none ∧
    byDoc (.pardon free []) another=none ∧
    byDoc (.pardon pardon []) {b with source:=b.source+1}=none ∧
    evaluate cover {letter:=true} [suit,suit] (.discharge b ⟨3,1⟩ (.previous (.setoff applyNow)))=none := by
  repeat' first | apply And.intro | rfl

def truck : Impediment.Cover :=
  ⟨Quality.goods.claim,⟨6,32,20,32,⟨1,1⟩,⟨8,1⟩,⟨5,2⟩,50⟩⟩
def hand (f : Accepted.File) (atTime := Moment.mk 5 2) :=
  evaluate truck {} [] (.discharge Quality.goods.claim atTime (.goods f))

theorem noncash :
    hand Accepted.proper=some (0,0) ∧
    hand {Accepted.proper with goods:={Accepted.proper.goods with place:=8}}=none ∧
    hand {Accepted.proper with goods:=Quality.truck 2 false}=none ∧
    hand Accepted.delayed ⟨5,3⟩=none ∧ hand Accepted.proper ⟨5,3⟩=none ∧
    hand {Accepted.proper with faulty:=true}=none ∧
    hand {Accepted.proper with decision:=Accepted.receipt .conflict}=some (0,0) := by
  repeat' first | apply And.intro | rfl

open Windup.Tests (debtor backing cut petition)
def secured : Impediment.Cover := ⟨debtor.obligation,backing.bond⟩
def endAt : Liquidation := ⟨debtor,1,cut,cut,.yes⟩
def liquid (ds : List Demand) (a := endAt) (place := secured) (v : Reading := {}) :=
  evaluate place v ds (.closure a)

theorem oneDay :
    liquid []=some (0,0) ∧ liquid [Windup.Tests.petition 1]=some (5,7) ∧
    liquid [Windup.Tests.petition 1,Windup.Tests.petition 1]=some (5,7) ∧
    liquid [Windup.Tests.petition 2]=some (0,0) ∧
    liquid [Windup.Tests.petition 2] endAt secured {concurrentFirst:=true}=some (5,7) ∧
    liquid [Windup.Tests.petition 3]=some (0,0) ∧
    liquid [Windup.Tests.late]=some (0,0) ∧
    liquid [Windup.Tests.late] endAt secured {letter:=true}=some (5,7) ∧
    liquid [{Windup.Tests.petition 1 with hi:=10}]=some (7,7) ∧
    liquid [{Windup.Tests.petition 1 with target:=7}]=some (0,0) := by
  repeat' first | apply And.intro | rfl

theorem notProof :
    liquid [Windup.Tests.petition 1] {endAt with noSuccessor:=.unknown}=none ∧
    liquid [Windup.Tests.petition 1] {endAt with noSuccessor:=.no}=none ∧
    liquid [Windup.Tests.petition 1] {endAt with known:=⟨13,1⟩}=none ∧
    liquid [Windup.Tests.petition 1] {endAt with record:={debtor with entry:={debtor.entry with
      kind:=.removal,ordinary:=.yes}}}=none ∧
    liquid [Windup.Tests.petition 1] endAt {secured with original:={secured.original with creditor:=2}}=none ∧
    liquid [Windup.Tests.petition 1] endAt {secured with original:={secured.original with deal:=99}}=none ∧
    liquid [Windup.Tests.petition 1] endAt {secured with surety:={secured.surety with closes:=⟨12,1⟩}}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.End.General.Tests
