import Dogma.CashVisit
import Dogma.PhysicalTests
set_option autoImplicit false
set_option maxHeartbeats 4900000
namespace Dogma.Venue.Attend.Cash.Tests

def literal := setAddress pay 21
def usualFile : File := ⟨literal,true,none⟩
def sameAddress := {literal with debtorHome:=.individual 21}
def reverse (c : Case) : File := ⟨c,true,some (toDebtor c)⟩
def elsewhere := setAddress pay 11

theorem terms :
    usual literal true=none ∧ costs literal true 16 []=[] ∧
    expected usualFile=some (fromDebtor pay) ∧
    expected {usualFile with complete:=false}=none ∧
    expected ⟨elsewhere,true,none⟩=none ∧
    expected (reverse elsewhere)=some (toDebtor elsewhere) ∧
    expected ⟨sameAddress,true,none⟩=some (fromDebtor sameAddress) ∧
    expected (reverse sameAddress)=some (toDebtor sameAddress) ∧
    expected (reverse literal)=none ∧
    expected ⟨{literal with pointers:={literal.pointers with otherTransaction:=some 34}},
      true,none⟩=none ∧
    expected ⟨setAddress Attend.Tests.individual 55,true,none⟩=
      some (fromDebtor Attend.Tests.individual) ∧
    seen usualFile ⟨5,0⟩ Attend.Tests.act=false ∧
    seen usualFile ⟨5,1⟩ Attend.Tests.act=true ∧
    seen usualFile ⟨5,1⟩ {Attend.Tests.act with deal:=18}=false := by
  repeat' first | apply And.intro | rfl

def transfer : Costs.Point.Direction := ⟨pay.claim,.transport,⟨.contract,20⟩⟩
theorem money :
    travel usualFile 16 []=[⟨10,16,[]⟩] ∧
    travel usualFile 16 [transfer]=[⟨20,16,[⟨.contract,20⟩]⟩] ∧
    travel usualFile 16 [{transfer with kind:=.material}]=[⟨10,16,[]⟩] ∧
    travel usualFile 16 [{transfer with debt:={pay.claim with deal:=18}}]=[⟨10,16,[]⟩] ∧
    travel usualFile 16 [transfer,{transfer with charge:=⟨.contract,10⟩}]=[] ∧
    travel (reverse elsewhere) 16 []=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Venue.Attend.Cash.Tests
