import Dogma.DatedReturn
set_option autoImplicit false
namespace Dogma.Deposit.Returned.Tests
open Trials

def dropAt (d i : Nat) := contract false (some (cancellation 20 d i))
def book (s : Sale) (cut := endDay 8) :=
  strict realty (tender realty) refunded cut s false
def why (s : Sale) (key : Option Key) (link : ReturnLink := ⟨30,8,true⟩) :=
  linked realty (tender realty) refunded (endDay 8) s link key
def paid (i : Nat) (o := false) :=
  strict realty (tender realty) (timeAt i) (endDay 8) (contract false none) o

theorem steps :
    Directions.Matter.request realty (tender realty) refunded ⟨7,4⟩ .author ⟨1,0,0,0⟩ .buyer
      (.sale (dropAt 7 4))=some (10,.money 1,100,some 0) ∧
    left realty refunded ⟨7,4⟩ (dropAt 7 4)=true ∧
    book (dropAt 7 4) ⟨8,2⟩=some ⟨.credited,0,false⟩ ∧
    book (dropAt 7 4) ⟨8,3⟩=some ⟨.left,0,false⟩ ∧
    book (dropAt 7 3)=some ⟨.refunded,100,false⟩ ∧
    book (renounced true)=some ⟨.refunded,100,false⟩ ∧
    book (contract false (some (cancellation 40 7 4)))=some ⟨.refunded,100,false⟩ ∧
    book (dropAt 8 1)=none ∧ book (dropAt 8 3)=none ∧
    book (dropAt 8 4) ⟨8,3⟩=some ⟨.refunded,100,false⟩ ∧
    book (dropAt 8 4)=some ⟨.left,0,false⟩ := by
  repeat' first | apply And.intro | rfl

theorem attribution :
    why (dropAt 7 4) (some 5)=true ∧ why (dropAt 7 4) (some 4)=false ∧
    why (dropAt 7 4) (some 5) ⟨30,8,false⟩=false ∧
    why (dropAt 7 4) (some 5) ⟨30,5,true⟩=false ∧
    why (dropAt 8 1) none=false ∧
    why (dropAt 8 2) none=true ∧ why (dropAt 8 2) (some 5)=false ∧
    why (dropAt 8 4) none=false ∧
    paid 2=some ⟨.refunded,100,true⟩ ∧ paid 2 true=some ⟨.refunded,100,false⟩ ∧
    paid 3=none ∧ paid 4=some ⟨.refunded,100,false⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Returned.Tests
