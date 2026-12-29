import Dogma.CurrencyReceipt
set_option autoImplicit false
namespace Dogma.Currency.Receipt

def paid : Posted := ⟨entry 2 10 9,.currency⟩
def paidByDoc : Posted := {paid with used:=.document}
def directScope : Scope := ⟨paid.transfer,native.permit⟩
def docScope : Scope := ⟨paid.transfer,viaLaw.permit⟩

theorem different_form :
    paid.transfer = paidByDoc.transfer ∧
    settlement .fields price viaLaw paid.transfer = some (settle 10 10) ∧
    settlement .fields price native paidByDoc.transfer = some (settle 10 10) ∧
    verify .suggested viaLaw docScope none = none ∧
    verify .suggested viaLaw docScope (some paidByDoc) = some (settle 10 10) ∧
    verify .suggested viaLaw docScope (some paid) = none ∧
    verify .suggested viaLaw directScope (some paid) = some (settle 10 10) ∧
    verify .required viaLaw directScope (some paid) = none ∧
    verify .required viaLaw docScope (some paidByDoc) = some (settle 10 10) ∧
    verify .suggested native directScope (some paidByDoc) = none := by decide

def other (e : Item Delivery) :=
  verify .suggested native {directScope with forPayment:=e} (some {paid with transfer:=e})

theorem not_interchangeable :
    verify .suggested native {directScope with forPayment:=entry 2 9 9} (some paid) = none ∧
    other (entry 2 9 9) = some (settle 10 9) ∧
    other {paid.transfer with what:={paid.transfer.what with recipient:=50}} = none ∧
    other {paid.transfer with what:={paid.transfer.what with giver:=50}} = none ∧
    other {paid.transfer with time:=⟨9,2⟩} = none ∧
    other {paid.transfer with deal:=66} = none ∧
    other (entry 1 10 9) = none ∧
    verify .suggested native ⟨paid.transfer,(within .unknown).permit⟩ (some paid) = none ∧
    verify .suggested native ⟨paid.transfer,(within .conflict).permit⟩ (some paid) = none ∧
    verify .suggested native ⟨paid.transfer,(within .no).permit⟩ (some paid) = none := by decide
end Dogma.Currency.Receipt
