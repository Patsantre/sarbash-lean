import Dogma.PromiseTriangle
import Dogma.BackingScheduleTests
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
namespace Dogma.Personal.Promise.Triangle.Tests
open Backing.Schedule.Tests (price goods)
def c (k : Option Nat) : Clause := ⟨100,(Backing.Schedule.Tests.price 10).price,Backing.Schedule.Tests.goods,⟨5,1⟩,40,⟨10,1⟩,2,k,0,⟨2,0⟩⟩
def pact (l : Option Nat) : Writing :=
  ⟨⟨1,c l,⟨1,1⟩⟩,⟨2,c l,⟨1,2⟩⟩,.family,none⟩
def ask (w : Writing) (p := Backing.Schedule.Tests.price 10) :=
  (review w p ⟨12,0⟩).map (fun z => (z.2.account.openAmount,z.2.request))
def limited := pact (some 30)
def q (n : Nat) : Suit := ⟨1,2,100,7,.money 1,n⟩
def other (k : Option Person) :=
  {limited with motive:=.request,side:=some ⟨1,0,5,k⟩}
def free (n : Nat) :=
  let z := {c (some 30) with consideration:=n}
  {limited with beneficiary:={limited.beneficiary with terms:=z},giver:={limited.giver with terms:=z}}
theorem triangle :
    ask limited=some (50,some (q 30)) ∧
    ask (pact none)=some (50,some (q 50)) ∧
    ask (pact (some 99))=some (50,some (q 50)) ∧
    ask {limited with giver:=(pact (some 31)).giver}=none ∧
    ask {limited with giver:={limited.giver with who:=0}}=none ∧
    ask {limited with beneficiary:={limited.beneficiary with who:=0}}=none ∧
    ask {limited with giver:={limited.giver with date:=⟨2,2⟩}}=none ∧
    ask (pact (some 0))=none ∧ ask limited (Backing.Schedule.Tests.price 60)=some (0,none) ∧
    ask limited {Backing.Schedule.Tests.price 10 with price:={(Backing.Schedule.Tests.price 10).price with source:=23}}=none ∧
    ask limited {Backing.Schedule.Tests.price 10 with last:=⟨11,1⟩}=none ∧
    source ⟨2,1,8⟩ (q 30)=some 8 ∧ source ⟨2,1,100⟩ (q 30)=some 30 ∧
    source ⟨0,1,100⟩ (q 30)=none ∧ source ⟨2,2,100⟩ (q 30)=none := by
  repeat' first | apply And.intro | rfl

theorem priceApart :
    fee limited=none ∧ fee (other none)=some [0,5] ∧ fee (other (some 1))=some [0] ∧
    fee (other (some 2))=some [5] ∧ fee (other (some 0))=some [] ∧
    ask (other none)=ask limited ∧ ask (other (some 2))=ask limited ∧
    ask (free 0)=ask limited ∧ ask (free 5)=none := by
  repeat' first | apply And.intro | rfl
def reverse := {limited with beneficiary:={limited.beneficiary with date:=⟨1,2⟩},giver:={limited.giver with date:=⟨1,1⟩}}
def otherDay := {c (some 30) with formation:=⟨1,0⟩}
theorem reversed :
    date limited=⟨1,2⟩ ∧ date reverse=⟨1,2⟩ ∧
    ask reverse=some (50,some (q 30)) ∧
    ask {limited with beneficiary:={limited.beneficiary with date:=⟨1,2⟩}}=ask limited ∧
    ask {limited with beneficiary:={limited.beneficiary with date:=⟨2,1⟩}}=none ∧
    ask {limited with beneficiary:={limited.beneficiary with terms:=otherDay},giver:={limited.giver with terms:=otherDay}}=none := by
  repeat' first | apply And.intro | rfl

def sameDay : Writing :=
  {limited with beneficiary:={limited.beneficiary with date:=⟨2,0⟩}}

def newPage : Backing.Schedule.Page :=
  {Backing.Schedule.Tests.page with terms:={Backing.Schedule.Tests.agreement with price:=101},version:=2}
def newClause := {c (some 30) with principal:=Dogma.Sale.fee newPage.terms}
def newPact := {limited with beneficiary:={limited.beneficiary with terms:=newClause},giver:={limited.giver with terms:=newClause}}
def stale := {Backing.Schedule.Tests.price 35 with contract:=newPage.terms,price:=newClause.principal}
def buyerOnly := {stale with buyerCopy:=⟨0,newPage⟩,signatures:={stale.signatures with draft:=2,votes:=[⟨1,2⟩,⟨0,2⟩]}}
def complete := {buyerOnly with sellerCopy:=⟨1,newPage⟩}

theorem signedCopy :
    ask sameDay (Backing.Schedule.Tests.price 35)=some (25,some (q 25)) ∧
    ask newPact stale=none ∧ ask newPact buyerOnly=none ∧
    ask newPact {complete with signatures:=stale.signatures}=none ∧
    ask newPact {complete with sellerCopy:=⟨0,newPage⟩}=none ∧
    ask newPact complete=some (26,some (q 26)) ∧
    ask limited complete=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Promise.Triangle.Tests
