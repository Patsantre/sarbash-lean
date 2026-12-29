import Dogma.SlotSchedule
set_option autoImplicit false
namespace Dogma.Fulfilment.Slots.Probe

def d (n : Nat) : Moment := ⟨n,0⟩
def goods : Bond := ⟨31,7,70,.agreement,1,2,.doAct,.thing 8,10⟩
def order : Quality.Order := ⟨goods,d 4,[⟨.term,11⟩]⟩
def deadlines : Plan := ⟨order,[⟨4,d 2,d 2⟩,⟨6,d 4,d 4⟩]⟩
def piece (id : Nat) (t : Moment) (n : Nat) (q := Evidence.yes) : Piece :=
  ⟨⟨⟨id,7,t,⟨31,1,2,.thing 8,n⟩⟩,11,true⟩,q⟩
def parcel (u : Moment) (last := piece 82 (d 4) 6) : Positive :=
  ⟨order,true,true,[piece 81 u 4,last]⟩
def via (u : Moment) (ds : List Reply := []) (t := d 4) :=
  answer .accepted .alternative (parcel u) t deadlines ds
def ok (event := 81) (t : Moment := ⟨3,1⟩) (payer := 2) (r := Evidence.yes) : Reply :=
  ⟨83,7,t,⟨payer,31,event,r⟩⟩

theorem common :
    resolve .alternative (d 4) (.doAct (parcel (d 2))) = some (.full goods) ∧
    resolve .alternative (d 4) (.doAct (parcel (d 3))) = some (.full goods) ∧
    via (d 2) = some (.proper goods) ∧ via (d 3) = none ∧
    via ⟨2,1⟩ = none ∧ via (d 2) [] ⟨3,9⟩ = none ∧
    via (d 2) [] (d 4) = some (.proper goods) := by decide

theorem distinctGrounds :
    answer .quoted .alternative (parcel (d 3)) (d 4) deadlines [ok] = none ∧
    via (d 3) [ok] = some (.acceptedLate goods) ∧
    via (d 3) [ok 81 ⟨4,1⟩] = none ∧
    via (d 3) [ok 81 ⟨4,1⟩] ⟨4,1⟩ = some (.acceptedLate goods) ∧
    via (d 3) [ok 81 (d 3)] = none ∧
    via (d 3) [ok 81 ⟨3,1⟩ 2 .unknown] = none ∧
    via (d 3) [ok 81 ⟨3,1⟩ 2 .no] = none ∧
    via (d 3) [ok 81 ⟨3,1⟩ 1] = none ∧
    via (d 3) [ok 82] = none ∧
    via (d 3) [{ok with uid:=82}] = none ∧
    via (d 3) [ok,{ok with uid:=84,time:=⟨3,2⟩}] = none := by decide

theorem binding :
    answer .quoted .alternative (parcel (d 2)) (d 4)
      {deadlines with order:={order with claim:={goods with key:=32}}} [] = none ∧
    answer .quoted .alternative (parcel (d 2)) (d 4)
      {deadlines with slots:=[⟨5,d 2,d 2⟩,⟨5,d 4,d 4⟩]} [] = none ∧
    answer .quoted .alternative (parcel (d 2) (piece 81 (d 4) 6)) (d 4) deadlines [] = none ∧
    answer .accepted .alternative (parcel (d 3) (piece 82 (d 4) 6 .unknown))
      (d 4) deadlines [ok] = none ∧
    answer .accepted .alternative (parcel (d 3)
      ⟨⟨⟨82,7,d 4,⟨31,1,2,.thing 9,6⟩⟩,11,true⟩,.yes⟩) (d 4) deadlines [ok] = none := by decide

def service : Bond := {goods with key:=33, object:=.service 8}
def terms : Instalments.Schedule.File := ⟨service,.service 8,2,[4,2,4]⟩
def one (id : Nat) (t : Moment) (n : Nat) : Piece :=
  ⟨⟨⟨id,7,t,⟨33,1,2,.service 8,n⟩⟩,11,true⟩,.yes⟩
def stop : Moment := ⟨4,1⟩
def job (mid : Nat) : Positive :=
  ⟨⟨service,stop,order.atPlace⟩,true,true,[one 91 (d 2) 4,one 92 (d mid) 2,one 93 stop 4]⟩
def stages (n : Nat) :=
  answer .quoted .alternative (job n) stop ⟨(job n).terms,daily terms 1 0 terms.parts⟩ []
def schedule (n : Nat) :=
  Instalments.Schedule.process terms .overall ((delivered (job n) stop).map paper)

theorem movedMiddle :
    resolve .alternative stop (.doAct (job 4)) = some (.full service) ∧
    schedule 3 = some [] ∧ stages 3 = some (.proper service) ∧
    schedule 4 = none ∧ stages 4 = none := by decide

end Dogma.Fulfilment.Slots.Probe
