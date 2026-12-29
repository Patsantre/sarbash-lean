import Dogma.NegativeBalance
import Dogma.NegativeTrials
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 9600000
namespace Dogma.Injury.Restraint.Again.Tests
open Restraint.Trials (t ask dollars offer signal)
open Redress.Fault.Trials (day)
def previous : Episode := ⟨16,duty t,offer⟩
def future : Episode :=
  ⟨17,duty t,{signal with start:=⟨6,1⟩,stop:=day 8,known:=day 7}⟩
def x : Suit := ⟨t,[previous,future],ask,⟨6,1⟩,day 8⟩
def closed := {x with events:=[previous]}
def money (n : Nat) : Item Delivery := ⟨51,1,⟨5,1⟩,⟨8,3,4,.money 9,n⟩⟩
def m : Recovery := ⟨previous,dollars,day 5,true,[],⟨previous,dollars,day 5,true⟩⟩
def view (s : Suit) (r := Reading.present) (z := m) :=
  let a := answer .holder r s z
  (a.1.map Episode.id,a.2.map Account.openAmount)
def variant (e : Episode) := view {x with events:=[previous,e]}
def changed (l : Lot) := variant {future with lot:=l}
def credited (n : Nat) := view x .present {m with payments:=[money n]}
theorem newThreat :
    view closed=([],some 2) ∧ view closed .history=([16],some 2) ∧
    view x=([17],some 2) ∧ view x .history=([16,17],some 2) ∧
    view {x with filed:=day 6}=([],some 2) ∧
    view {x with filed:=day 5}=([16],some 2) ∧
    view {x with heard:=⟨6,2⟩}=([],some 2) ∧
    view {x with filed:=day 8}=([],some 2) ∧
    view {x with filed:=day 12,heard:=day 13} .history=([],some 2) ∧
    changed {future.lot with danger:=.unknown}=([],some 2) ∧
    changed {future.lot with danger:=.no}=([],some 2) ∧
    changed {future.lot with actor:=9}=([],some 2) ∧
    variant {future with dutyAt:={duty t with key:=9}}=([],some 2) ∧
    variant {future with id:=16}=([],none) := by decide

theorem paid :
    credited 1=([17],some 1) ∧ credited 2=([17],some 0) ∧
    view x .present {m with liable:=false}=([17],none) ∧
    view x .present {m with episode:=future}=([17],none) ∧
    view x .present {m with payments:=[money 1,money 1]}=([17],none) ∧
    view x .present {m with payments:=[{money 2 with what:={(money 2).what with recipient:=5}}]}
      =([17],some 2) ∧
    view {x with terms:={t with compatible:=.no}}=([],some 2) ∧
    view {x with asked:={ask with byWhom:=5}}=([],some 2) ∧
    view {x with asked:={ask with object:=.other 4}}=([],some 2) := by decide
def other : Episode := ⟨19,duty t,{offer with stop:=⟨5,2⟩}⟩
def two := {x with events:=[previous,other,future]}
def change := {m with episode:=other}
def amended := {change with record:={m.record with episode:=other}}
def alter := {previous with lot:=other.lot}

theorem separate :
    view two=([17],some 2) ∧
    view two .present change=([17],none) ∧
    view two .present amended=([17],some 2) ∧
    view {two with events:=[other,previous,future]} .present change=([17],none) ∧
    view {two with events:=[alter,future]} .present {m with episode:=alter}=([17],none) ∧
    view two .present {m with loss:={dollars with units:=3}}=([17],none) ∧
    view two .present {m with loss:={dollars with victim:=5}}=([17],none) ∧
    view two .present {m with known:=day 6}=([17],none) ∧
    view two .present {amended with payments:=[money 1]}=([17],some 1) ∧
    view two .present {amended with liable:=false,record:={amended.record with liable:=false}}=([17],none) := by decide
end Dogma.Injury.Restraint.Again.Tests
