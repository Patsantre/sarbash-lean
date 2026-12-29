import Dogma.ThirdLodging
set_option autoImplicit false
namespace Dogma.Deposit.Third.Tests
open Trials Actor
def transfer : Foreign.Tender := {frame:=forDebtor (.money 1) 31 5 100,due:=⟨5,0⟩}
def allowed (f : File) := right .listed f transfer

theorem reasons :
    allowed money=true ∧ allowed (locations false true)=false ∧
    allowed (locations true false)=false ∧ allowed (locations false false)=true ∧
    allowed {money with context:={money.context with visit:={visit with site:=11}}}=false ∧
    allowed (incapable true false)=true ∧ allowed (incapable true true)=false ∧
    allowed (conflict 21 true)=true ∧ allowed (conflict 20 true)=false ∧
    allowed (conflict 21 false)=false ∧ allowed (delay true false)=true ∧
    allowed (delay false true)=true ∧ allowed proceeds=false ∧
    allowed (promised proceeds .simple)=false ∧
    allowed {money with office:=judicial true}=false ∧
    allowed {money with office:={notary with who:=31}}=false ∧
    allowed {money with context:={money.context with ready:=false}}=false ∧
    allowed {money with context:={money.context with visit:={visit with moment:=⟨5,2⟩}}}=false ∧
    right .listed money {transfer with due:=⟨5,1⟩}=false ∧
    right .listed money {transfer with selectPerson:=[.contract]}=false := by
  repeat' first | apply And.intro | rfl

def place : Contribution :=
  ⟨⟨1,17,moment,⟨7,31,40,.money 1,100⟩⟩,20,true⟩
def unit (q : Contribution) := credit .listed money transfer q moment
def give (x : Delivery) := unit {place with receipt:={place.receipt with what:=x}}

theorem distinguish :
    unit place=100 ∧ deposited money place=false ∧ unit (tender money)=0 ∧
    unit {place with accepted:=false}=0 ∧
    unit {place with forWhom:=21}=0 ∧
    unit {place with receipt:={place.receipt with uid:=8}}=0 ∧
    give {place.receipt.what with giver:=30}=0 ∧
    give {place.receipt.what with recipient:=20}=0 ∧
    give {place.receipt.what with units:=99}=0 ∧
    credit .listed money transfer place ⟨5,0⟩=0 ∧
    credit .listed proceeds transfer place moment=0 ∧
    may .literalLoose .listed {sample with t:=transfer,obstacle:={}}=true ∧
    may .byObstruction .listed {sample with t:=transfer,obstacle:={}}=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Third.Tests
