import Dogma.RiskBySubjectProof
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
namespace Dogma.Cession.NoticeRisk.Subject.Tests


def mv : Move := ⟨11,17,7,2,3,6,⟨1,0⟩⟩
def debt : Right :=
  ⟨⟨7,17,21,.agreement,2,3,.doAct,.money 1,100⟩,.ordinary,⟨⟨3,0⟩,none,none⟩⟩
def sale (n : Nat) : Bank.Placement := ⟨debt,mv,⟨3,6,true,true,n⟩,{},1,true,110,120⟩
def allSale := sale 100
def day (n : Nat) : Moment := ⟨n,0⟩
def msg (d : Nat) : Mail.Letter := ⟨mv,6,2,6,true,true,⟨1,1⟩,some (day d)⟩
def post (xs : List Mail.Letter) : Post := ⟨.yes,xs,[]⟩
def slow := post [msg 4]
def fast := post [msg 2]
def payer (who n : Nat) : Forward.Pay := ⟨18,17,day 3,⟨7,2,who,.money 1,n⟩⟩
def one := payer 3 100
def goods : Bank.Placement :=
  {allSale with r := {debt with b := {debt.b with object := .thing 8}}}

def move := fromSale goods
def delivery := {one with what:={one.what with object:=.thing 8}}
def status (f : Post) (p := delivery) (x := move) :=
  (effect x f p).map fun q =>
    (q.1.bearer,q.1.canWithhold,q.2.actualHolder,q.2.event.what.recipient,q.2.credited,q.2.balance)

theorem positions :
    NoticeRisk.inspect goods (day 2) slow = none ∧
    Subject.inspect move (day 2) slow = some ⟨some 6,true,none⟩ ∧
    Subject.inspect move (day 3) fast = some ⟨none,true,some ⟨mv,.mayAsk,true⟩⟩ ∧
    Subject.inspect move (day 3) (post [msg 3]) = none ∧
    Subject.inspect move (day 3) {slow with inventory:=.unknown} = none ∧
    Subject.inspect {move with permission:=false} (day 3) slow = none ∧
    Subject.inspect (fromSale allSale) (day 2) slow = NoticeRisk.inspect allSale (day 2) slow := by
  repeat' first | apply And.intro | rfl

theorem actual :
    status slow = some (some 6,true,6,3,100,0) ∧
    status fast = some (none,true,6,3,0,100) ∧
    status (add slow mv 6 (day 2)) = some (none,true,6,3,0,100) ∧
    status (add slow mv 3 (day 2)) = some (none,false,6,3,0,100) ∧
    status slow {delivery with what:={delivery.what with units:=49}} =
      some (some 6,true,6,3,49,51) ∧
    status (post [msg 3]) = none ∧
    status slow one = none ∧
    status slow {delivery with what:={delivery.what with recipient:=6}} = none ∧
    status slow {delivery with uid:=11} = none := by
  repeat' first | apply And.intro | rfl

theorem shared :
    let less := {goods with bargain:={goods.bargain with quantity:=40}}
    let part := fromSale {less with facts:={less.facts with divisible:=true}}
    Subject.inspect (fromSale less) (day 3) slow = none ∧
    Subject.inspect part (day 3) slow = some ⟨some 6,true,none⟩ ∧
    status slow delivery part = none := by
  intro less part
  exact ⟨rfl,rfl,rfl⟩
end Dogma.Cession.NoticeRisk.Subject.Tests
