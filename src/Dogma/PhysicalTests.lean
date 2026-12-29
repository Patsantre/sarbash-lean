import Dogma.PhysicalVisit

set_option autoImplicit false
namespace Dogma.Venue.Attend.Tests
def individual := {pay with creditorHomeAtBirth:=.individual 55}
def company := {misc with debtorHome:=.company 12}
def atHome := setAddress pay 11
def visit := fromDebtor pay
def act : Item Visit := ⟨5,17,⟨5,1⟩,visit⟩

theorem cash :
    usual individual true=some ⟨pay.claim,10,20,55⟩ ∧
    usual pay true=some ⟨pay.claim,10,20,21⟩ ∧
    usual pay false=none ∧ usual atHome true=none ∧
    pickup atHome (toDebtor atHome)=true ∧
    pickup atHome (fromDebtor atHome)=false ∧
    pickup atHome {toDebtor atHome with debt:={pay.claim with source:=12}}=false ∧
    pickup pay (toDebtor pay)=false ∧
    costs pay true 12 []=[⟨10,12,[]⟩] ∧
    costs pay true 12 [⟨pay.claim,.transport,⟨.contract,20⟩⟩]=
      [⟨20,12,[⟨.contract,20⟩]⟩] ∧
    appears pay ⟨5,1⟩ visit act=true ∧
    appears pay ⟨5,0⟩ visit act=false ∧
    appears pay ⟨5,1⟩ visit {act with what:={visit with site:=11}}=false ∧
    appears pay ⟨5,1⟩ visit {act with what:={visit with who:=20}}=false := by
  repeat' first | apply And.intro | rfl

theorem last :
    usual misc true=some ⟨misc.claim,20,10,11⟩ ∧
    usual company true=some ⟨misc.claim,20,10,12⟩ ∧
    usual (setAddress misc 11) true=none ∧
    usual {misc with pointers:={otherTransaction:=some 12}} true=none ∧
    usual (shortAt 1) true=none ∧ usual (shortAt 2) true=some (toDebtor (shortAt 2)) ∧
    usual (carrier none) true=none ∧ usual {pay with category:=.bank [] none} true=none ∧
    usual {prohibition with category:=.residual} true=none ∧
    usual {misc with claim:={misc.claim with debtor:=20}} true=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Venue.Attend.Tests
