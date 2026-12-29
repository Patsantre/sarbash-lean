import Dogma.RiskSale
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 15000000
namespace Dogma.Indemnify.Sale.Tests
open Indemnify.Trials (day window tax valuation court loss remit cut)
open Survival (judgment)
def participation : Record := ⟨1,2,3,day 1,day 3,10,10,81,12,.yes⟩
def transfer : Bond := ⟨4,31,12,.agreement,1,2,.doAct,.right 81,10⟩
def file (a : Agreement) (f : Dossier.Fact) (l : Loss) : Case :=
  ⟨transfer,participation,a,Trials.event a,⟨31,12,3,day 5,day 7,f⟩,l⟩
def refusal := file tax (.refusal 8 3) (loss tax 32 60)
def stock := {refusal with terms:=valuation}
def exchange : Quote := ⟨2,3,32,1,10,10,8,day 8,day 10,.yes⟩
def quote (z : Quote) := amount window stock (some z)
def fees := {court with rate:=.fraction 10000 none}
def personal := {fees with subject:=.own 17}
def suit := file fees (.demand 9 .privatePerson 3) (loss fees 21 110000)
def own := file personal (.demand 9 .privatePerson 3) (loss personal 22 100)
def fixed (v : Survival.Status) (x := Survival.standard) :=
  award window suit none (some (judgment v)) x

theorem twoMeasures :
    amount window refusal none=some 60 ∧ quote exchange=some 20 ∧
    quote {exchange with afterPrice:=10}=some 0 ∧
    amount window refusal (some exchange)=none ∧ amount window stock none=none ∧
    quote {exchange with count:=9}=none ∧ quote {exchange with issuer:=4}=none ∧
    quote {exchange with connected:=.unknown}=none ∧ quote {exchange with unit:=21}=none ∧
    quote {exchange with holder:=3}=none ∧ quote {exchange with known:=day 31}=none ∧
    (obligation stock.terms 20).creditor=2 ∧
    volume (obligation tax 60) cut [remit 3 60]=0 ∧
    volume (obligation tax 60) cut [remit 2 60]=60 := by
  repeat' first | apply And.intro | rfl

theorem previous :
    amount window own none=some 100 ∧ amount window suit none=some 110000 ∧
    amount window {own with loss:=suit.loss} none=none ∧
    amount window {suit with sale:={participation with former:=day 3}} none=none ∧
    amount window {suit with sale:={participation with acquired:=day 5}} none=none ∧
    amount window {suit with sale:={participation with issued:=11}} none=none ∧
    amount window {suit with sale:={participation with cause:=13}} none=none ∧
    amount window {suit with base:={transfer with object:=.money 81}} none=none ∧
    afterLoss suit window (judgment .invalid)=true ∧
    afterLoss suit window {judgment .invalid with recognized:=day 7}=false := by
  repeat' first | apply And.intro | rfl

theorem defects :
    fixed .invalid=[(.invalid,some 110000)] ∧ fixed .unformed=[(.unformed,some 110000)] ∧
    fixed .invalid ⟨true,false⟩=[(.invalid,some 0)] ∧
    fixed .unformed ⟨true,false⟩=[(.unformed,some 110000)] ∧
    fixed .invalid ⟨false,true⟩=[(.invalid,some 110000)] ∧
    fixed .unformed ⟨false,true⟩=[(.unformed,some 0)] ∧
    award window suit none none ⟨false,true⟩=
      [(.valid,some 110000),(.invalid,some 110000),(.unformed,some 0)] ∧
    award window {suit with terms:={fees with ownValid:=false}} none
      (some (judgment .valid)) Survival.standard=[(.valid,some 0)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Sale.Tests
