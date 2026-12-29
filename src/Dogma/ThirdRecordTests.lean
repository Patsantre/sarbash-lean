import Dogma.ThirdRecord
import Dogma.BankPathTests
import Dogma.CarriageTrials

set_option autoImplicit false
namespace Dogma.Receipt.Independent.Tests
open Venue Bank.Path Bank.Path.Tests

def paid : CopyOf Row := ⟨⟨4,2⟩,100,.executed,Bank.Path.Tests.personal,.yes⟩

theorem bankBook :
    transfer path endDay paid=true ∧
    transfer path ⟨4,1⟩ paid=false ∧
    transfer path endDay {paid with issued:=⟨4,0⟩}=false ∧
    transfer path endDay {paid with kind:=.instruction}=false ∧
    transfer path endDay {paid with about:=main}=false ∧
    transfer path endDay {paid with issuer:=300}=false ∧
    transfer path endDay {paid with about:={Bank.Path.Tests.personal with uid:=59}}=false ∧
    transfer (record [mid,main]) endDay paid=false := by
  repeat' first | apply And.intro | rfl

def waybill : CopyOf Carriage.Leg := ⟨⟨3,2⟩,51,.waybill,Carriage.a,.yes⟩
def dispatch := shipment Carriage.terms true Carriage.route endDay

theorem shipBook :
    dispatch waybill=true ∧ dispatch {waybill with issuer:=20}=false ∧
    dispatch {waybill with issuer:=52,about:=Carriage.b}=false ∧
    dispatch {waybill with about:=Carriage.wrong}=false ∧
    dispatch {waybill with genuine:=.unknown}=false := by
  repeat' first | apply And.intro | rfl

def parcel : Bond := ⟨7,17,2,.agreement,20,10,.doAct,.right 6,1⟩
def entry : Item Registration := ⟨8,17,⟨5,0⟩,⟨7,2,20,10,6,.yes⟩⟩
def extract (x : Item Registration) : CopyOf Registration := ⟨endDay,80,.title,x,.yes⟩
def recorded (x : Item Registration) := transition parcel 80 x endDay (extract x)

theorem landBook :
    recorded entry=true ∧ recorded {entry with what:={entry.what with parcel:=7}}=false ∧
    recorded {entry with what:={entry.what with recorded:=.unknown}}=false ∧
    recorded {entry with what:={entry.what with buyer:=11}}=false ∧
    recorded {entry with what:={entry.what with source:=1}}=false ∧
    transition parcel 81 entry endDay (extract entry)=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Receipt.Independent.Tests
