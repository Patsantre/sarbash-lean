import Dogma.CessionShipmentMoney
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000
namespace Dogma.Cession.Shipment.Tests
open Cession.Trials (m)
open Mail.Trials (bare letter inbox)

def right := {bare with terms:={bare.terms with due:=⟨7,2⟩}}
def price : Exchange.Intention := .sale 1 80 ⟨7,1⟩
def file : File :=
  ⟨⟨right,m,23,24,⟨3,6,true,true,100⟩,price,some price⟩,
      1,8,91,13,⟨1,0⟩,⟨4,1⟩,⟨4,2⟩,⟨7,3⟩,⟨8,1⟩,true⟩

def goods (id d n : Nat) : Item Delivery := ⟨id,17,⟨d,1⟩,⟨8,3,2,.thing 91,n⟩⟩
def wire (n : Nat) : Item Delivery := ⟨32,23,⟨7,0⟩,⟨24,6,3,.money 1,n⟩⟩
def further (n : Nat) : Item Delivery := ⟨33,17,⟨8,2⟩,⟨7,2,6,.money 1,n⟩⟩
def ledger : Ledger := ⟨[goods 30 2 35,goods 31 3 25],[wire 80],[further 60]⟩
def term : Rider := ⟨23,m,13,supply file,file.deliveryDue,6,3,⟨5,1⟩⟩
def rule : Risk := ⟨[],true,true,.yes⟩
def box := inbox [letter m 3 6 1]
def cut : Moment := ⟨10,0⟩
def ask (l := ledger) (s := rule) (a := Return.Allocation.equalUnit) (f := file)
    (v := Defence.Reading.held) (w := Return.Test.list) :=
  calculate f box l v cut s a w

theorem linked :
    ask ledger=some (40,.due 32 0) ∧
    ask ledger rule .entire=some (40,.due 80 0) ∧
    ask ledger rule (.value 20)=some (40,.due 20 0) ∧
    ask ledger rule .unpriced=some (40,.assess) ∧
    ask ledger rule .equalUnit file .held .together=some (40,.outside) ∧
    ask {ledger with forSale:=[wire 60]}=some (40,.due 24 0) ∧
    ask {ledger with fromDebtor:=[further 50]}=some (40,.assess) ∧
    ask {ledger with fromDebtor:=[]}=some (40,.assess) ∧
    ask {ledger with goods:=[goods 30 3 100]}=some (0,.outside) ∧
    ask ledger {rule with finalLoss:=.unknown}=some (40,.assess) ∧
    ask ledger {rule with finalLoss:=.no}=some (40,.outside) := by
  repeat' first | apply And.intro | rfl

def under (x : Rider) (b := true) := ask ledger {rule with terms:=[x],allowed:=b}
def shifted (p : Nat) (v : Defence.Reading) :=
  ask ledger rule .equalUnit {file with available:=⟨6,p⟩} v

theorem allocation :
    under term=some (40,.outside) ∧ under term false=ask ledger ∧
    under {term with contract:=13}=ask ledger ∧ under {term with buyer:=2}=ask ledger ∧
    under {term with supplyFor:={supply file with key:=9}}=ask ledger ∧
    under {term with supplyFor:={supply file with object:=.thing 92}}=ask ledger ∧
    under {term with cutoff:=⟨4,2⟩}=ask ledger ∧
    under {term with move:={m with id:=12}}=ask ledger ∧
    under {term with agreed:=⟨5,2⟩}=ask ledger ∧ under {term with objection:=14}=ask ledger ∧
    ask ledger {rule with complete:=false}=some (40,.assess) ∧
    shifted 1 .held=ask ledger ∧ shifted 2 .held=some (0,.outside) ∧
    shifted 2 .basis=ask ledger := by
  repeat' first | apply And.intro | rfl

theorem negative :
    ask {ledger with goods:=[goods 30 2 35,goods 30 3 25]}=none ∧
    ask {ledger with goods:=[goods 32 2 60]}=none ∧
    ask {ledger with goods:=[goods 30 5 60]}=none ∧
    ask {ledger with goods:=[{goods 30 2 60 with what:=⟨8,3,6,.thing 91,60⟩}]}=none ∧
    ask {ledger with goods:=[{goods 30 2 60 with what:=⟨8,3,2,.thing 92,60⟩}]}=none ∧
    ask {ledger with forSale:=[{wire 80 with what:=⟨24,6,3,.money 2,80⟩}]}=none ∧
    ask {ledger with fromDebtor:=[{further 60 with what:=⟨7,2,3,.money 1,60⟩}]}=none ∧
    ask {ledger with fromDebtor:=[{further 60 with time:=⟨8,1⟩}]}=none ∧
    ask ledger rule .equalUnit {file with submitted:=⟨7,1⟩}=none ∧
    ask ledger rule .equalUnit {file with interlocked:=false}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Shipment.Tests
