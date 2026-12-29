import Dogma.InjuryPlace
set_option autoImplicit false
namespace Dogma.One.Injury.Tests
open Priority Venue

def broken : Item Event := ⟨4,7,⟨5,1⟩,⟨.property 8,20,10,true,true,true⟩⟩
def title : Dogma.One.Injury.Site := ⟨.property 8,20,⟨5,1⟩⟩
def personal := {broken with what:={broken.what with interest:=.personal 2}}
def held := {title with interest:=.personal 2}
def payment : Venue.Case :=
  {pay with claim:=⟨4,7,4,.injury,10,20,.doAct,.money 1,6⟩,born:=broken.time}
def wire := {payment with category:=.bank [Bank.a] none}
def investigate := route broken title 8 6

theorem damage :
    positions broken title=some (10,20) ∧ positions personal held=some (10,20) ∧
    positions personal title=none ∧ positions broken {title with interest:=.property 9}=none ∧
    positions broken {title with holder:=21}=none ∧
    positions broken {title with asOf:=⟨5,2⟩}=none ∧
    positions {broken with what:={broken.what with caused:=false}} title=none ∧
    positions {broken with what:={broken.what with wrongful:=false}} title=none ∧
    positions {broken with what:={broken.what with harm:=false}} title=none ∧
    route personal held 8 6 gap payment=none := by decide

theorem addresses :
    investigate gap payment=some [21] ∧ investigate gap wire=some [33] ∧
    investigate gap {payment with category:=.bank [] none}=some [] ∧
    investigate gap (setAddress payment 57)=some [57] ∧
    investigate {gap with specific:=.unknown} payment=none ∧
    investigate {gap with clashWithNature:=true} payment=none ∧
    investigate gap {payment with born:=⟨5,2⟩}=none ∧
    investigate gap {payment with claim:={payment.claim with key:=5}}=none ∧
    investigate gap {payment with claim:={payment.claim with creditor:=21}}=none ∧
    route broken title 8 5 gap payment=none := by
  repeat' first | apply And.intro | rfl
end Dogma.One.Injury.Tests
