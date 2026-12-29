import Dogma.LotWording

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Amount.PieceOrder.Repeat.Tests
open Components MixedPayment

def obligation : Bond := ⟨114,230,51,.agreement,7,19,.doAct,.money 3,1000⟩
def due : Debt := ⟨200,300,500,0,0,0⟩
def pay (id pos n : Nat) : Item Delivery :=
  ⟨id,230,⟨12,pos⟩,⟨114,7,19,.money 3,n⟩⟩
def history (es : List (Item Delivery)) : Data := ⟨obligation,due,⟨12,5⟩,es⟩
def initial (n : Nat) := pay 81 2 n
def finalPay (n : Nat) := pay 82 4 n
def one := history [finalPay 600]
def pair (n m : Nat) := history [initial n,finalPay m]
def pieces (c : Nat) : List Lot :=
  [⟨.capital,c⟩,⟨.costs,200⟩,⟨.charge,300⟩,⟨.capital,500-c⟩]
def term : Pact.Term := ⟨obligation,7,19,[(.costs,.fee)]⟩
def doc : Document := ⟨73,230,⟨12,1⟩,⟨term,true,pieces 208⟩⟩
def ins := Instructions.parts doc .yes
def why := LegalBasis.specific 73 (pieces 208)
def left : Parts := ⟨0,108,292,0⟩
def fullBook := Journal.post 82 ⟨200,192,208,0⟩ (.closed left)
def twoBook (x y : Parts) := Journal.post 81 x (.post 82 y (.closed left))
def rowA : Parts := ⟨1,0,208,0⟩
def rowB : Parts := ⟨199,192,0,0⟩
def book209 := twoBook rowA rowB
def legal := Journal.post 82 ⟨200,300,100,0⟩ (.closed ⟨0,0,400,0⟩)


def signed (i : Interval) : Sheet := ⟨doc.uid,doc.deal,doc.time,⟨doc.what,i⟩⟩
def byReceipt := signed .payment
def result (f : Data) (d := byReceipt) (e := Evidence.yes) :=
  (interpret f d e).bind fun a => a.2.remaining
def renewed := Source.renewed 73 (pieces 208)
def changed := Journal.post 81 rowA (.post 82 ⟨183,0,208,0⟩ (.closed ⟨16,300,84,0⟩))

theorem sameTerms :
    interpret one byReceipt .yes = some (renewed,fullBook) ∧
    interpret one (signed .series) .yes = some (.earlier why,fullBook) ∧
    interpret (pair 209 391) (signed .series) .yes = some (.earlier why,book209) ∧
    interpret (pair 209 391) byReceipt .yes = some (renewed,changed) ∧
    result (pair 209 391) byReceipt .no=some ⟨0,0,400,0⟩ ∧
    result (pair 209 391) byReceipt .unknown=none ∧
    result (pair 209 391) byReceipt .conflict=none := by
  repeat' first | apply And.intro | rfl

theorem limits :
    result (pair 1 599)=some ⟨0,109,291,0⟩ ∧
    result (pair 207 393)=some ⟨15,300,85,0⟩ ∧
    result (pair 208 392)=some ⟨16,300,84,0⟩ ∧
    result (pair 209 391)=some ⟨16,300,84,0⟩ ∧
    result (history [initial 209,pay 84 3 209,finalPay 182])=some ⟨100,300,0,0⟩ ∧
    result (pair 599 1)=some ⟨0,109,291,0⟩ ∧
    result (pair 500 500)=none ∧ result (pair 501 500)=none := by
  repeat' first | apply And.intro | rfl

theorem authenticity :
    result (pair 209 391) {byReceipt with time:=⟨12,2⟩}=none ∧
    result (pair 209 391) {byReceipt with uid:=81}=none ∧
    result (history [initial 209,pay 81 4 391])=none ∧
    result (history [initial 209,pay 82 2 391])=none ∧
    result (history [finalPay 391,initial 209])=none ∧
    result (history [initial 209,{finalPay 391 with what:=⟨114,7,18,.money 3,391⟩}])=none ∧
    result (history [initial 209,pay 82 6 391])=none ∧
    result (pair 209 391) {byReceipt with what:=
      ⟨{doc.what with term:={term with acceptedBy:=18}},.payment⟩}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Amount.PieceOrder.Repeat.Tests
