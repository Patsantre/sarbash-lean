import Dogma.LoanReceipt

set_option autoImplicit false
namespace Dogma.Bilateral.History.Trial
open Receipt

def start : DealFile := ⟨some stated,8,issued⟩
def out (amount : Nat) : Item Delivery :=
  {issued with what:={issued.what with units:=amount}}

theorem variation :
    atIssue .exactAmount start ⟨1,0⟩ = none ∧
    atIssue .exactAmount start ⟨1,1⟩ = some primary ∧
    atIssue .exactAmount {start with terms:=some {stated with time:=⟨1,1⟩}} ⟨1,1⟩ =
      some primary ∧
    atIssue .permittedPart {start with terms:=some {stated with time:=⟨1,2⟩}} ⟨1,2⟩ = none ∧
    atIssue .exactAmount {start with issue:=out 40} ⟨1,1⟩ = none ∧
    atIssue .permittedPart {start with issue:=out 40} ⟨1,1⟩ = some {primary with units:=40} ∧
    atIssue .permittedPart {start with issue:=out 81} ⟨1,1⟩ = none ∧
    atIssue .permittedPart {start with terms:=none} ⟨1,1⟩ = none ∧
    atIssue .permittedPart {start with key:=9} ⟨1,1⟩ = none := by decide

def pay (i n p : Nat) : Item Delivery := ⟨i,7,⟨1,p⟩,⟨8,10,20,.money 1,n⟩⟩
def first : History := ⟨start,[],pay 2 40 2,⟨1,5⟩⟩
def second : History := ⟨start,[first.payment],pay 3 40 3,⟨1,5⟩⟩
def ask (i p : Nat) : Address := ⟨8,i,10,20,⟨1,p⟩⟩
def paper : DebtPaper := ⟨6,8,10,20,⟨1,1⟩⟩
def demanded (i p : Nat) : Documents := ⟨some (ask i p),some paper,true⟩
def view (h : History) (d : Documents) :=
  (review .exactAmount h d ⟨.each,.always⟩).map fun z =>
    (z.state.prior.openAmount,z.state.after.openAmount,z.need.signed,z.additional.isSome)

def readAt (p : Nat) := view {first with payment:=pay 2 40 p} (demanded 2 p)

theorem sequence :
    readAt 0 = none ∧ readAt 1 = none ∧
    readAt 2 = some (80,40,true,true) ∧
    view second (demanded 3 3) = some (40,0,true,true) ∧
    view {second with payment:=pay 3 41 3} (demanded 3 3) = none ∧
    view {second with payment:=pay 2 40 3} (demanded 2 3) = none ∧
    view {second with payment:=pay 8 40 3} (demanded 8 3) = none ∧
    view {second with payment:=pay 3 40 2} (demanded 3 2) = none ∧
    view {second with payment:=pay 3 40 6} (demanded 3 3) = none := by
  repeat' first | apply And.intro | rfl

def misdirect (d : Delivery) :=
  view {second with prior:=[{first.payment with what:=d}]} (demanded 3 3)

theorem limits :
    misdirect ⟨8,10,21,.money 1,40⟩ = none ∧
    misdirect ⟨8,11,20,.money 1,40⟩ = none ∧
    misdirect ⟨8,10,20,.money 2,40⟩ = none ∧
    misdirect ⟨9,10,20,.money 1,40⟩ = none ∧
    view {first with payment:={first.payment with deal:=17}} (demanded 2 2) = none ∧
    view first ⟨none,none,false⟩ = some (80,40,false,false) ∧
    view first (demanded 2 0) = some (80,40,false,false) ∧
    view first (demanded 3 2) = some (80,40,false,false) ∧
    view first (demanded 2 3) = some (80,40,false,false) ∧
    view first (demanded 2 1) = some (80,40,true,true) := by
  repeat' first | apply And.intro | rfl

def proofOf (answer : Reply) :=
  signed .exactAmount first (demanded 2 2) ⟨.each,.always⟩ answer
def response : Address := ⟨8,2,20,10,⟨1,3⟩⟩

theorem acknowledged :
    proofOf ⟨response,some 40,false,none⟩ = some true ∧
    proofOf ⟨response,some 80,false,none⟩ = some false ∧
    proofOf ⟨response,none,false,some ⟨6,true,some 40⟩⟩ = some true ∧
    proofOf ⟨response,none,false,some ⟨6,true,some 80⟩⟩ = some false ∧
    proofOf ⟨response,none,false,some ⟨6,false,some 40⟩⟩ = some false ∧
    proofOf ⟨response,none,false,some ⟨7,true,some 40⟩⟩ = some false ∧
    proofOf ⟨{response with whenAt:=⟨1,1⟩},some 40,false,none⟩ = some false := by
  repeat' first | apply And.intro | rfl

end Dogma.Bilateral.History.Trial
