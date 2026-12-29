import Dogma.OffsetTriangleTests
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Offset.Triangle.Early
open Forms

def sameDay (stamp : Moment) (wire := 10) :=
  {file 5 5 5 60 wire with mayPay:=true,mail:=mail [{letter 20 stamp with sent:=move.date}]}

def compare (f : File) :=
  (acquire f.price (day 20)).map fun s =>
    let n := proposed f (day 5) 38 40
    let a := Cut.boundary f.mail move (day 20)
    (knownBy f.price,Hearing.verdict {} (original f s n) (day 5),
       Cut.screen {} (proof f) a (day 20),permit {} f s (statement 40) (day 20))

def cash := sameDay move.date
def unproved := sameDay move.date 0
def counted := [1,60,40,30,20,10,50,1,2]
def blocked := [1,60,0,30,60,50,90,0,0]

theorem sameInstant :
    compare cash=some (day 3,.yes,.yes,.yes) ∧
    bill {} cash 40=some counted ∧ bill {} (sameDay ⟨6,1⟩) 40=some counted ∧
    bill {} (sameDay (day 7)) 40=some counted ∧
    bill {} {cash with mayPay:=false} 40=some blocked ∧
    bill {} {cash with freeBefore:=false} 40=some blocked ∧
    bill {} {cash with recordedBirth:=some (day 3)} 40=some counted ∧
    bill {} {cash with recordedBirth:=some ⟨3,1⟩} 40=none ∧
    timing {} {cash with recordedBirth:=some ⟨3,1⟩} (.received move.date) (day 20)=.conflict := by
  repeat' first | apply And.intro | rfl

theorem withoutPayment :
    compare unproved=some (day 6,.no,.yes,.unknown) ∧ bill {} unproved 40=none ∧
    compare {unproved with recordedBirth:=some (day 4)}=some (day 6,.yes,.yes,.yes) ∧
    bill {} {unproved with recordedBirth:=some (day 4)} 40=some [1,60,40,40,20,10,60,1,2] ∧
    bill {} {unproved with recordedBirth:=some (day 6)} 40=some [1,60,0,40,60,50,100,0,0] ∧
    bill {} (sameDay ⟨6,1⟩ 0) 40=some [1,60,40,40,20,10,60,1,2] := by
  repeat' first | apply And.intro | rfl

theorem enough (v f s n t u w)
    (arrival : Cut.boundary f.mail f.price.event.move t=.received u)
    (room : f.mayPay=true) (date : fitsDate f=true) (paid : f.price.wire=some w)
    (early : w.time.earlier u=true) :
    permit v f s n t=.yes ↔ Links f s n ∧ n.what.received=some t ∧
      Cut.screen v (proof f) (.received u) t=.yes ∧ Hearing.verdict {} (original f s n) t=.yes := by
  have e := earlierWire f w u room date paid early v
  simp [permit_iff,Conditions,arrival,timing,date,e]
end Dogma.Offset.Triangle.Early
