import Dogma.CessionFiction
import Dogma.CessionTransit
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5100000
namespace Dogma.Cession.Mail.Fiction.Trial
open Cession.Trials (m deal)
open Mail.Trials (bare letter inbox)
def earlier := letter m 6 9 1
def tied := letter m 6 9 2
def later := letter m 6 9 3
def now : Moment := ⟨9,2⟩
def goods := {bare with b:={bare.b with object:=.thing 8}}
def tender (r : Right) (n : Nat) : Item Delivery :=
  ⟨18,17,now,⟨7,2,3,r.b.object,n⟩⟩
def ask (r : Right) (x : Item Delivery) (ls : List Letter) (v := Reading.writing) :=
  (onOld r m (deal true true) true (inbox ls v) x).map
    (fun z => (z.actualHolder,z.event.what.recipient,z.credited,z.balance,z.unapplied))
def result (ls : List Letter) (n := 100) := ask bare (tender bare n) ls
theorem letters :
    result [later]=some (6,3,100,0,0) ∧ result []=result [later] ∧
    result [{earlier with reached:=none}]=result [] ∧
    result [earlier]=some (6,3,0,100,100) ∧ result [tied]=none ∧
    result [earlier,tied]=result [earlier] ∧ result [tied,earlier]=result [earlier] ∧
    result [{earlier with written:=false}]=result [] ∧
    ask bare (tender bare 100) [{earlier with written:=false}] .oralAlso=result [earlier] ∧
    result [{earlier with about:={m with key:=8}}]=result [] ∧
    result [letter m 3 9 1]=result [earlier] ∧ result [letter m 7 9 1]=result [] ∧
    wait (inbox [earlier]) now m=true ∧ wait (inbox [letter m 3 9 1]) now m=false := by
  repeat' first | apply And.intro | rfl

theorem physical :
    result [] 30=some (6,3,30,70,0) ∧ result [] 101=some (6,3,100,0,1) ∧
    ask goods (tender goods 30) []=some (6,3,30,70,0) ∧
    ask goods (tender goods 100) []=some (6,3,100,0,0) ∧
    ask goods (tender goods 30) [earlier]=some (6,3,0,100,30) ∧
    ask goods (tender bare 30) []=none ∧
    ask bare {tender bare 30 with uid:=m.id} []=none ∧
    ask bare {tender bare 30 with time:=m.date} []=none ∧
    ask bare {tender bare 30 with what:=⟨7,2,7,.money 1,30⟩} []=none ∧
    (opened goods m).current.b.direct (tender goods 100)=false := by
  repeat' first | apply And.intro | rfl
def impossible := {earlier with sent:=now}
theorem reversal :
    result [impossible] 117=none ∧ result [impossible,later] 117=none ∧
    result [earlier,impossible] 117=none ∧
    result [earlier] 117=some (6,3,0,100,117) ∧
    result [later] 117=some (6,3,100,0,17) ∧
    result [{impossible with reached:=none}] 117=result [] 117 ∧
    result [{impossible with about:={m with deal:=18}}] 117=result [] 117 := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Mail.Fiction.Trial
