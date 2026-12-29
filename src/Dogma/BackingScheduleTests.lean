import Dogma.BackingSchedule
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
namespace Dogma.Backing.Schedule.Tests
open Personal.Promise.Window (names)
def goods : Bond := ⟨8,11,27,.agreement,1,0,.doAct,.thing 17,1⟩
def delivery : Item Delivery := ⟨1,11,⟨2,1⟩,⟨8,1,0,.thing 17,1⟩⟩
def payment (n : Nat) (t : Moment) (id := 3) : Item Delivery :=
  ⟨id,11,t,⟨7,0,1,.money 1,n⟩⟩
def agreement : Sale.Terms := ⟨11,27,⟨2,0⟩,1,0,17,1,100,8,7⟩
def votes : Origin.Assembly := ⟨1,0,[],1,[⟨1,1⟩,⟨0,1⟩]⟩
def page : Page := ⟨1,agreement,⟨5,1⟩,40,⟨10,1⟩⟩
def price (n : Nat) (t := Moment.mk 10 1) : Plan :=
  ⟨Personal.loan 7 100,1,goods,17,delivery,⟨5,1⟩,40,⟨10,1⟩,
    [payment 40 ⟨5,1⟩ 2,payment n t],agreement,votes,⟨1,page⟩,⟨0,page⟩⟩
def ask (p : Plan) := (answer p names ⟨12,0⟩).map fun z =>
  (z.1,z.2.account.openAmount,z.2.request.map (·.qty))
theorem sale :
    ask (price 60)=some (true,0,none) ∧
    ask (price 59)=some (false,1,some 1) ∧
    ask (price 60 ⟨10,2⟩)=some (false,0,none) ∧
    ask {price 60 with paid:=[payment 39 ⟨5,1⟩ 2,payment 61 ⟨10,1⟩]}=some (false,0,none) ∧
    ask {price 60 with paid:=[payment 100 ⟨5,1⟩ 2]}=some (true,0,none) ∧
    ask {price 60 with paid:=[payment 100 ⟨5,1⟩ 1]}=none ∧
    ask {price 60 with delivered:={delivery with what:={delivery.what with recipient:=4}}}=none ∧
    ask {price 60 with delivered:={delivery with what:={delivery.what with object:=.thing 18}}}=none ∧
    ask {price 60 with paid:=[{payment 100 ⟨5,1⟩ with deal:=12}]}=none ∧
    ask {price 60 with goods:={goods with key:=7}}=none ∧
    ask {price 60 with currency:=2}=none := by
  repeat' first | apply And.intro | rfl
theorem sameSale :
    ask {price 60 with goods:={goods with source:=28}}=none ∧
    ask {price 59 with goods:={goods with source:=999}}=none ∧
    ask {price 59 with contract:={agreement with origin:=998}}=none ∧
    ask {price 60 with contract:={agreement with price:=101}}=none ∧
    ask {price 60 with signatures:={votes with votes:=[⟨1,1⟩,⟨0,2⟩]}}=none ∧
    ask {price 60 with delivered:={delivery with time:=⟨2,0⟩}}=none ∧
    ask {price 60 with delivered:={delivery with uid:=27}}=none ∧
    ask (price 59)=some (false,1,some 1) := by
  repeat' first | apply And.intro | rfl
end Dogma.Backing.Schedule.Tests
