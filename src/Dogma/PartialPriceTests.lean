import Dogma.PartialDates
import Dogma.PriceTrials
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000
namespace Dogma.Injury.Price.Partial.Tests
open Trials (q one stores quotes)
open Redress.Fault.Trials (day)
def cash : Item Delivery := ⟨1,17,⟨5,1⟩,⟨31,10,20,.money 9,10⟩⟩
def two : File :=
  ⟨stores,31,day 4,{one with quantity:=3},cash,true,day 6,none,false,day 10,q 21 5 10::quotes,
    ⟨stores.claim,31,day 4,{one with quantity:=3},cash⟩⟩
def site := {two with town:=Venue.delivered}
def paid (n : Nat) := {cash with what:={cash.what with units:=n}}
def atCourt := {site with decision:=some (day 9),grounds:=true}
def check (f : File) :=
  (options f).map (fun z => (z.1,z.2.1.1.place,z.2.1.2,z.2.2.1.place,z.2.2.2))
def send (e : Delivery) := check {site with receipt:={cash with what:=e}}

theorem cities :
    let a := (1,21,Result.priced 10 10,21,Result.priced 4 8)
    let b := (2,7,Result.priced 5 10,7,Result.priced 6 6)
    check two=[a,b] ∧ check site=[b] ∧
    check {site with town:=Venue.setAddress site.town 21}=[] ∧
    check {two with town:=Venue.setAddress two.town 21}=[a] ∧
    check {two with town:=Venue.setAddress two.town 7}=[b] ∧
    check atCourt=[b,(2,7,.priced 5 10,7,.priced 7 7)] ∧
    check {atCourt with grounds:=false}=[b] ∧
    check {atCourt with decision:=some (day 4)}=[] ∧
    check {site with quotes:=q 7 5 8::quotes}=[] ∧
    check {site with quotes:=[q 7 5 5]}=[(2,7,.priced 5 10,7,.noQuote)] ∧
    check {site with quotes:=[{q 7 5 5 with known:=⟨4,0⟩}]}=[] := by
  intro a b;repeat' first | apply And.intro | rfl

theorem actual :
    check {site with voluntary:=false}=[] ∧ check {site with receipt:=paid 0}=[] ∧
    check {site with receipt:=paid 6}=[] ∧ check {site with receipt:=paid 15}=[] ∧
    check {site with receipt:={cash with deal:=18}}=[] ∧
    send {cash.what with giver:=20}=[] ∧ send {cash.what with recipient:=10}=[] ∧
    send {cash.what with forKey:=7}=[] ∧ send {cash.what with object:=.money 8}=[] ∧
    check {site with lost:=⟨5,2⟩}=[] ∧ check {site with lost:=⟨2,0⟩}=[] ∧
    check {site with filed:=⟨5,2⟩}=[(2,7,.priced 5 10,7,.priced 5 5)] ∧
    check {site with filed:=⟨5,1⟩}=[] ∧ check {site with filed:=⟨5,0⟩}=[] := by
  repeat' first | apply And.intro | rfl
def shift := {site.town.claim with key:=19}
def different := {site with town:={site.town with claim:=shift}}
theorem initial :
    site.town.claim.key=7 ∧ check different=[] ∧
    check {different with link:={site.link with initial:=shift}}=check site ∧
    check {site with lost:=⟨4,1⟩}=[] ∧
    check {site with need:={site.need with quantity:=4}}=[] ∧
    check {site with receipt:={cash with time:=⟨5,2⟩}}=[] ∧
    check {site with link:={site.link with harm:=32}}=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Price.Partial.Tests
