import Dogma.EarnestPenalty
import Dogma.EarnestSuccess
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Dogma.Earnest.Preliminary.Trial
def future : Bargain.Terms := ⟨7,1,2,9,4,1,100,⟨8,2⟩,.afterDelivery⟩
def plan : Plan := ⟨6,future,21,22,[(.buyer,.conclude future),(.seller,.conclude future)],⟨6,1⟩⟩
def base (p := plan) : File := ⟨p,[⟨1,p,true,⟨1,1⟩⟩,⟨2,p,true,⟨1,2⟩⟩],⟨1,2⟩,.yes⟩
def clause : Clause := ⟨24,(21,22),plan,1,2,10,1,none⟩
def agree (c := clause) : Record :=
  ⟨base plan,c,[⟨c,1,true,⟨1,3⟩⟩,⟨c,2,true,⟨1,4⟩⟩],⟨1,4⟩,some true⟩
def x := agree clause
def cash : Item Delivery := ⟨20,6,⟨1,5⟩,⟨24,1,2,.money 1,10⟩⟩
def t : Moment := ⟨7,1⟩
def vote (p : Person) (w := future) : Bargain.Signature := ⟨w,p,true,⟨5,p⟩,⟨5,p⟩⟩
def mainFile : SaleFile := ⟨6,[vote 1,vote 2],⟨5,2⟩,.yes⟩
def now (v : Addition) (y := x) (e := cash) (m := mainFile) := success y e m t v
def paper : Forfeit.Writing.Offer :=
  ⟨⟨1,true⟩,⟨2,true⟩,[(debt plan .buyer,.missing)],.signed,.signed,true,⟨10,0,none⟩,true⟩
def fine : Fine := ⟨plan,paper,⟨1,3⟩,.yes⟩
def amount (p := paper) := amountFor x.promise t .buyer {fine with paper:=p}
theorem made :
    main x.promise t=some (debt plan .buyer,debt plan .seller) ∧
    main (base {plan with promised:=plan.promised++[(.buyer,.give (.money 1) 10)]}) t=none ∧
    main (base {plan with promised:=[(.buyer,.conclude future),(.seller,.give (.thing 9) 4)]}) t=none ∧
    main (base {plan with sale:={future with product:=8}}) t=none ∧
    main (base {plan with id:=7}) t=none ∧
    main {x.promise with marks:=[]} t=none ∧
    status x .ordinary t=some .excluded ∧ status x .special t=some .applies ∧
    status {x with lawAllows:=some false} .special t=some .excluded ∧
    status {x with lawAllows:=none} .special t=some .unresolved ∧
    status {x with marks:=[]} .special t=some .notAgreed := by
  repeat' first | apply And.intro | rfl

theorem media :
    placed x .special cash t=some ⟨0,some 6,true,true⟩ ∧
    placed x .ordinary cash t=none ∧ placed x .special {cash with deal:=7} t=none ∧
    placed x .special {cash with time:=⟨1,3⟩} t=none ∧
    placed x .special {cash with what:={cash.what with recipient:=3}} t=none ∧
    placed x .special {cash with what:={cash.what with forKey:=21}} t=none ∧
    amount paper=some 10 ∧ amount {paper with form:=.oral}=none ∧
    amount {paper with subject:=[(debt plan .buyer,.quality)]}=none ∧
    amount {paper with creditor:=⟨2,false⟩}=none ∧
    amountFor x.promise t .seller fine=none ∧
    amountFor x.promise t .buyer {fine with plan:={plan with sale:={future with price:=99}}}=none := by
  repeat' first | apply And.intro | rfl

def toPrice := agree {clause with ifSuccess:=some .towardPrice}
def over := agree {clause with amount:=110}
def big := {cash with what:={cash.what with units:=110}}
def seller := agree {clause with payer:=2,recipient:=1}
def swapped := {cash with what:={cash.what with giver:=2,recipient:=1}}

theorem course :
    now .returnMoney=some ⟨0,10,0,100⟩ ∧ now .useAsPayment=some ⟨10,0,0,90⟩ ∧
    now .noDefault=some ⟨0,0,10,100⟩ ∧ now .returnMoney toPrice=some ⟨10,0,0,90⟩ ∧
    now .useAsPayment over big=some ⟨100,0,10,0⟩ ∧
    now .useAsPayment seller swapped=some ⟨0,10,0,100⟩ ∧
    now .useAsPayment x cash {mainFile with signs:=[vote 1]}=none ∧
    now .useAsPayment x cash {mainFile with signs:=[vote 1,vote 2 {future with quantity:=3}]}=none ∧
    now .useAsPayment x cash {mainFile with concluded:=⟨6,1⟩}=some ⟨10,0,0,90⟩ ∧
    now .useAsPayment x cash {mainFile with concluded:=⟨6,2⟩}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Earnest.Preliminary.Trial
