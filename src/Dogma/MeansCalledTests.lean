import Dogma.MeansCalledBook
import Dogma.SecondDemandTests
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8900000
namespace Dogma.Secondary.Means.Instant.Called.Tests
open Instant.Test (facts item bank showOne real served paid)
open Secondary.Trials (cut)
open Presentation (send)

def direct : Calendar := ⟨.firstReply,false,none⟩
def seven : Calendar := ⟨.afterTerm,false,none⟩
def loan : Calendar := {seven with loan:=true}
def short : Calendar := {seven with other:=some (.terms,3)}
def demand := {facts with principal:={facts.principal with term:=.demand}}
def missing := {facts with principal:={facts.principal with term:=.missing}}
def alone := {demand with otherRight:=.no}
def ninety := {demand with opposite:=Means.Trials.passive 99}
def endDay : Moment := ⟨9,99⟩
def later : Moment := ⟨10,0⟩
def reads (a : Docket) (w := direct) (t := cut) :=
  (consult w {} a t).map (fun rows => rows.map (fun y => showOne y.2))
def attempt (d : Facts) (n := 1) (w := direct) (t := cut) (debit := 0) :=
  examine w {} {item debit d with bank:=bank debit t} {send n with time:=t}

theorem beforeStatement :
    Presentation.examine {} (item 0 demand) (send 1)=none ∧
    Presentation.examine {} (item 100 alone) (send 1)=none ∧
    attempt demand=some .no ∧ attempt missing=some .no ∧
    attempt alone 1 direct cut 100=some .no ∧
    attempt demand 1 seven=some .no ∧
    reads (item 0 demand)=some [[100,100,0,0,0,0,0,0]] ∧
    reads (item 0 demand) seven=some [[100,100,0,0,0,0,0,0]] ∧
    reads (item 100 alone)=some [[100,0,100,0,0,0,0,0]] ∧
    reads (real demand)=some [[70,70,0,0,0,0,0,30]] ∧
    reads {real demand with entries:=[served,{served with uid:=15,time:=⟨3,3⟩}]}=
      reads (real demand) := by
  repeat' first | apply And.intro | rfl

theorem time :
    elapsed seven (item 0 alone) cut=false ∧
    elapsed seven (item 0 alone) endDay=false ∧
    elapsed seven (item 0 alone) later=true ∧
    attempt alone 100 direct=some .yes ∧
    attempt alone 1 seven=some .no ∧
    attempt alone 1 seven endDay=some .no ∧
    attempt alone 100 seven later=some .yes ∧
    attempt alone 100 loan later=some .no ∧
    attempt alone 100 short cut=some .yes ∧
    attempt demand 1 seven later=some .no ∧
    attempt ninety 1 seven later=some .yes ∧
    attempt ninety 2 seven later=some .no ∧
    attempt {demand with right:=.no} 1 seven later=some .no := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    attempt {demand with otherRight:=.unknown}=some .unknown ∧
    attempt {demand with barred:=true}=some .yes ∧
    attempt {demand with opposite:={demand.opposite with
      b:={demand.opposite.b with object:=.money 2}}}=some .yes ∧
    attempt {demand with opposite:={demand.opposite with
      b:={demand.opposite.b with creditor:=4}}}=some .yes ∧
    attempt {demand with otherBirth:=⟨6,6⟩}=some .yes ∧
    attempt {demand with birth:=⟨2,2⟩}=none ∧
    reads {item 0 demand with entries:=[paid true 70 12 ⟨6,6⟩]}=reads (item 0 demand) ∧
    reads {item 0 demand with entries:=[paid true 70 12 ⟨6,4⟩]}=
      some [[100,30,0,70,70,0,0,0]] ∧
    examine direct {} (item 0 alone) {send 1 with what:={(send 1).what with principalCall:=5}}=none ∧
    examine direct {} (item 0 alone) {send 1 with time:=later}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.Means.Instant.Called.Tests
