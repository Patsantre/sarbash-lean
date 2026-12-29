import Dogma.ThirdSliceBook
import Dogma.ThirdLodgingTests
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3400000
namespace Dogma.Deposit.Third.Slice.Tests
open Trials Actor
open Third.Tests (place transfer)

def offer (n : Nat) : Foreign.Tender :=
  {frame:=forDebtor (.money 1) 31 5 n,due:=⟨5,0⟩,partRules:=[⟨.terms,7,some 5,some 41⟩]}
def part := offer 41
def paid (n : Nat) := {place with receipt:={place.receipt with what:={place.receipt.what with units:=n}}}
def stamp := paid 41
def answer := report .listed money part
def clear : Summary := ⟨[(.overdue,.absence)],41,59⟩
def openDebt : Summary := ⟨[(.overdue,.absence)],0,100⟩

theorem example41 :
    byLaw money=true ∧ Foreign.must .listed part=true ∧ debtor money part=true ∧
    may .byObstruction .listed ⟨part,⟨true,false,false,false,false,false,false,true⟩,
      none,.notary,false,false⟩=true ∧
    right .listed money part=false ∧ credit .listed money part stamp moment=0 ∧
    enter .listed money part=true ∧
    answer [] moment=some openDebt ∧ answer [stamp] ⟨5,0⟩=some openDebt ∧
    answer [stamp] moment=some clear ∧ answer [stamp,stamp] moment=none ∧
    answer [stamp,{stamp with receipt:={stamp.receipt with uid:=97}}] moment=none ∧
    amount .listed money transfer place moment=100 ∧
    amount .listed money transfer place moment=credit .listed money transfer place moment := by
  repeat' first | apply And.intro | rfl

def stampAt (x : Item Delivery) := answer [{stamp with receipt:=x}] moment
theorem failures :
    answer [paid 40] moment=some openDebt ∧ answer [paid 100] moment=some openDebt ∧
    answer [{stamp with accepted:=false}] moment=some openDebt ∧
    answer [{stamp with forWhom:=19}] moment=some openDebt ∧
    stampAt {stamp.receipt with what:={stamp.receipt.what with giver:=30}}=some openDebt ∧
    stampAt {stamp.receipt with what:={stamp.receipt.what with recipient:=20}}=some openDebt ∧
    stampAt {stamp.receipt with time:=⟨5,0⟩}=some openDebt ∧
    stampAt {stamp.receipt with uid:=8}=some openDebt ∧
    amount .listed money (offer 40) (paid 40) moment=0 ∧
    debtor money (offer 40)=false ∧ debtor money {part with divisible:=false}=false ∧
    enter .listed money {part with partRules:=[⟨.terms,7,some 5,some 42⟩]}=false ∧
    enter .listed money {part with allTogether:=true}=false ∧
    enter .listed money {part with due:=moment}=false ∧
    enter .listed money {part with selectPerson:=[.essence]}=false := by
  repeat' first | apply And.intro | rfl

def paths (f : File) := reasons .listed f part
theorem compare :
    paths (locations false true)=[] ∧ paths (locations false false)=[(.overdue,.absence)] ∧
    paths (incapable true false)=[(.overdue,.incapacity)] ∧ paths (incapable true true)=[] ∧
    paths (conflict 21 true)=[(.overdue,.dispute)] ∧ paths (conflict 20 true)=[] ∧
    paths (delay true false)=[(.overdue,.evasion)] ∧
    paths (delay true true)=[(.overdue,.evasion),(.overdue,.delay)] ∧
    amount .listed (delay true true) part stamp moment=41 ∧
    paths {money with office:=judicial true}=[] ∧ paths proceeds=[] ∧
    paths {money with context:={money.context with prevents:=[]}}=[] := by
  repeat' first | apply And.intro | rfl

def papers : Foreign.Tender :=
  {part with frame:={forDebtor (.right 72) 30 5 41 with directions:=[instruction true true]}}
def paperStamp : Contribution := ⟨⟨1,17,moment,⟨7,30,40,.right 72,41⟩⟩,20,true⟩
theorem direct :
    report .listed paper papers [paperStamp] moment=some ⟨[(.order,.absence)],41,59⟩ ∧
    amount .listed paper papers {paperStamp with receipt:={paperStamp.receipt with uid:=6}} moment=0 ∧
    amount .listed paper papers stamp moment=0 ∧
    amount .listed paper {papers with frame:={papers.frame with directions:=[]}} paperStamp moment=0 ∧
    amount .listed {paper with security:=some 73} papers paperStamp moment=0 := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Third.Slice.Tests
