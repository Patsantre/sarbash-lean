import Dogma.PropertyClosing

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
namespace Dogma.Substitute.Receipt.Property.Tests
open Closing (Assignment)

def original : Bond := ⟨41,7,102,.agreement,10,20,.doAct,.thing 45,1⟩
def spare : Bond := ⟨99,75,115,.agreement,40,60,.doAct,.money 1,16⟩
def since : Moment := ⟨1,1⟩
def eve : Moment := ⟨4,99⟩
def received : Moment := ⟨5,0⟩
def offer (o : Object) (n : Nat) : File :=
  let terms : Terms := ⟨103,41,10,20,⟨2,0⟩,true,.substitute,o,n,false⟩
  let e : Item Delivery := ⟨104,7,received,⟨41,10,20,o,n⟩⟩
  ⟨terms,[terms],[⟨10,103⟩,⟨20,103⟩],⟨{e with time:=⟨3,0⟩},103,e⟩,false⟩
def cash := offer (.money 1) 30
def chattel := offer (.thing 7) 1
def note := offer (.right 8) 1
def claim : Cession.Right :=
  ⟨⟨8,88,105,.agreement,3,10,.doAct,.money 1,53⟩,.ordinary,⟨⟨12,1⟩,some 51,some 52⟩⟩
def gift : Assignment :=
  ⟨claim,⟨104,88,8,3,10,20,received⟩,⟨10,20,true,true,53⟩,{},⟨false,false,0,⟨false,false⟩,none,⟨false,false⟩⟩⟩
def changed : Cession.Right := {claim with b:={claim.b with creditor:=20}}
def opening : Book := ⟨[original,spare],none⟩
def presented : Book := ⟨[original,spare],some claim⟩
def afterGift : Book := ⟨[spare],some changed⟩
def afterCash : Book := ⟨[spare],none⟩
def tryGift (x : Assignment) := post since original note (some x) presented [spare] received

theorem moneyOrItem :
    post since original cash none opening [spare] ⟨2,0⟩=some ⟨none,opening⟩ ∧
    post since original cash none opening [spare] eve=some ⟨none,opening⟩ ∧
    post since original cash none opening [spare] received=some ⟨some received,afterCash⟩ ∧
    post since original chattel none opening [spare] received=some ⟨some received,afterCash⟩ ∧
    post since original {chattel with domestic:=true} none opening [spare] received=
      some ⟨some received,afterCash⟩ ∧
    post since original cash none afterCash [] received=none := by
  repeat' first | apply And.intro | rfl

theorem moneyLimits :
    post since original {cash with votes:=[⟨10,103⟩]} none opening [spare] received=none ∧
    post since original {cash with trace:={cash.trace with
      dispatched:={cash.trace.dispatched with time:=⟨1,2⟩}}} none opening [spare] received=none ∧
    post since original {cash with trace:={cash.trace with
      receipt:={cash.trace.receipt with what:={cash.trace.receipt.what with units:=29}}}}
      none opening [spare] received=none ∧
    post since original {cash with trace:={cash.trace with
      receipt:={cash.trace.receipt with time:=⟨2,1⟩}}} none opening [spare] received=none := by
  repeat' first | apply And.intro | rfl

theorem title :
    post since original note (some gift) presented [spare] eve=some ⟨none,presented⟩ ∧
    tryGift gift=some ⟨some received,afterGift⟩ ∧
    changed.terms=⟨⟨12,1⟩,some 51,some 52⟩ ∧ changed.b.creditor=20 ∧
    post since original note (some gift) afterGift [] received=none ∧
    post since original note none opening [spare] received=none := by
  repeat' first | apply And.intro | rfl

theorem wrongRight :
    tryGift {gift with right:={claim with terms:={claim.terms with due:=⟨13,1⟩}}}=none ∧
    tryGift {gift with move:={gift.move with next:=21}}=none ∧
    tryGift {gift with move:={gift.move with date:=eve}}=none ∧
    tryGift {gift with move:={gift.move with id:=106}}=none ∧
    tryGift {gift with bargain:={gift.bargain with quantity:=52}}=none ∧
    post since original note (some gift) ⟨[original,spare],some changed⟩ [spare] received=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Substitute.Receipt.Property.Tests
