import Dogma.PleaDelivery
import Dogma.PleaTermTests
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 3300000
namespace Dogma.Personal.Plea.Bargain.Tests
open Catalogue
open Obligations.Surety (DebtorPosition)
open Promise.Window (names)
def sale : Dogma.Sale.Terms := ⟨11,27,⟨2,0⟩,1,0,17,1,70,8,7⟩
def accepted : Origin.Assembly := ⟨1,0,[],1,[⟨1,1⟩,⟨0,1⟩]⟩
def contract (p : Dogma.Sale.Terms) (n : Nat) (e:=false) : History :=
  let page : Text := ⟨1,p,n,3,4,e⟩
  ⟨⟨p,accepted,[],⟨5,0⟩⟩,3,4,e,n,(1,page),(0,page)⟩
def missing := contract sale 70
def got (n : Nat) : Item Delivery := ⟨80,11,⟨3,1⟩,⟨8,1,0,.thing 17,n⟩⟩
def sent (n : Nat) : History := {missing with record:={missing.record with events:=[got n]}}
def clause : Writing := ⟨true,true,[⟨some 8,10⟩]⟩
def restricted := {names with guaranty:={names.guaranty with totalPaymentLimit:=some 40}}
def ask (x : History) (n : Nat) (s:=DebtorPosition.silent) (v:=View.combined) (c:=names) :=
  submit x c v clause s n

theorem actual :
    ask missing 70=some ⟨8,70,70,true,0⟩ ∧
    ask missing 70 .waivedObjections=some ⟨8,70,70,true,0⟩ ∧
    ask missing 70 .admittedDebt=some ⟨8,70,70,true,0⟩ ∧
    ask missing 0=some ⟨8,0,70,true,70⟩ ∧
    ask missing 0 .silent .personal=some ⟨8,0,0,false,70⟩ ∧
    ask missing 71=none ∧
    ask (sent 70) 1=none ∧
    ask (sent 70) 0=some ⟨8,0,0,true,70⟩ := by
  repeat' first | apply And.intro | rfl

theorem part :
    ask (sent 40) 30=some ⟨8,30,30,true,40⟩ ∧
    ask (sent 40) 30 .waivedObjections .combined restricted=some ⟨8,30,30,true,40⟩ ∧
    ask (sent 40) 30 .admittedDebt .combined restricted=some ⟨8,30,30,true,40⟩ ∧
    ask (sent 40) 10 .silent .clause=some ⟨8,10,10,false,60⟩ ∧
    ask (sent 40) 11 .silent .clause=none ∧
    ask (sent 40) 11 .silent .combined=some ⟨8,11,30,true,59⟩ ∧
    ask (sent 39) 31 .silent .combined restricted=some ⟨8,31,31,true,39⟩ ∧
    ask (sent 30) 10 .silent .combined restricted=some ⟨8,10,40,true,40⟩ := by
  repeat' first | apply And.intro | rfl

theorem outside :
    ask {missing with dueDay:=5} 0=none ∧
    ask {missing with supplyDay:=4} 0=none ∧
    ask (contract sale 70 true) 70=none ∧
    ask (contract sale 70 true) 0=some ⟨8,0,0,true,70⟩ ∧
    ask {missing with record:={missing.record with events:=[got 10,got 10]}} 0=none ∧
    ask {missing with record:={missing.record with events:=[{got 10 with deal:=99}]}} 0=none ∧
    ask {missing with record:={missing.record with events:=[
      {got 10 with what:={(got 10).what with recipient:=2}}]}} 0=none ∧
    ask (sent 71) 0=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Plea.Bargain.Tests
