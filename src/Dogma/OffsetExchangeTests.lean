import Dogma.OffsetExchange
import Dogma.OffsetRegisterTests
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000
namespace Dogma.Offset.Register.Exchange.Trials
open Hearing.Examples
def app (ban : Bool) : Hearing.File :=
  let f := record 100 100 100
  {f with prohibited:=ban,d:={f.d with notice:={f.d.notice with what:={f.d.notice.what with received:=none}}}}
def file (ban : Bool) : Registry :=
  {rights:=fun i => if i=10 then some (money 10 100 true 2)
    else if i=20 then some (money 20 100 false 1) else none,
   born:=fun _ => some (atDay 0),
   acts:=fun i => if i=43 then some (app ban) else none,
   copies:=fun i => if i=99 then some ⟨43,(app ban).d.notice.what⟩ else none}
def receipt := Tests.receipt 30 99 3 1
def x : Item Delivery := ⟨31,17,⟨3,2⟩,⟨10,2,1,.money 9,100⟩⟩
def y : Item Delivery := ⟨32,17,⟨3,3⟩,⟨20,1,2,.money 9,100⟩⟩
def both := [receipt,event x,event y]
def showAt (ban : Bool) (t : Nat) (events := both) := do
  let r := file ban
  let s ← report r {} events ⟨3,t⟩
  let a ← left r s 10
  let b ← left r s 20
  return (a,b,s.money 10,s.money 20,s.offset 10,s.offset 20)
theorem hundred :
    showAt true 1=some (100,100,0,0,0,0) ∧
    showAt true 2=some (0,100,100,0,0,0) ∧ showAt true 3=some (0,0,100,100,0,0) ∧
    showAt false 0=some (100,100,0,0,0,0) ∧ showAt false 1=some (0,0,0,0,100,100) ∧
    showAt false 2=none ∧
    showAt true 3 [receipt,event x,event {y with what:={y.what with recipient:=1}}]=none ∧
    showAt true 3 [receipt,event x,event {y with what:={y.what with units:=80}}]=some (0,20,100,80,0,0) ∧
    showAt true 4 (both ++ [event {y with uid:=33,time:=⟨3,4⟩}])=none := by
  repeat' first | apply And.intro | rfl

theorem live :
    ∃ z z', run (file true) {} {} both=some z ∧ run (file false) {} {} [receipt]=some z' ∧
       (∀ j, left (file true) z j=left (file false) z' j) ∧
       z.money 10 > z'.money 10 ∧ z.money 20 > z'.money 20 ∧
       z.offset 10 < z'.offset 10 ∧ z.offset 20 < z'.offset 20 := by
  let z := apply (apply (apply {} (.stop 43)) (.paid 10 100)) (.paid 20 100)
  let u := apply {} (.net 43 10 20 100)
  exact ⟨z,u,rfl,rfl,comparison (file true) (file false) rfl {} {} receipt 43 x y
    (by decide) rfl rfl rfl z u rfl rfl⟩

end Dogma.Offset.Register.Exchange.Trials
