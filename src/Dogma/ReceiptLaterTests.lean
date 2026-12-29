import Dogma.ReceiptLater
import Dogma.ActiveLoanTests
set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.Later.Tests
open Receipt Trial Checks

def zero : Need := ⟨false,false,false⟩
def note : Need := ⟨true,false,false⟩
def back : Need := ⟨false,true,false⟩
def both : Need := ⟨true,true,false⟩
def mark : Need := ⟨true,false,true⟩
def later40 : Entry := ⟨pay 2 40 2,⟨some (ask 2 3),none,true⟩,none⟩
def receipt (n : Nat) (i : Nat) : Reply :=
  ⟨⟨8,2,20,10,⟨1,i⟩⟩,some n,false,none⟩
def waiting (e : Entry) := check .ongoing f e

theorem timing :
    check .ongoing {f with cut:=⟨1,2⟩} later40=some (40,zero,zero) ∧
    check .atReceipt f later40=some (40,zero,zero) ∧
    check .ongoing {f with cut:=⟨1,3⟩} later40=some (40,zero,note) ∧
    waiting {later40 with answer:=some (receipt 40 2)}=some (40,zero,zero) ∧
    waiting {later40 with answer:=some (receipt 40 7)}=some (40,zero,note) ∧
    waiting {later40 with answer:=some (receipt 80 4)}=some (40,zero,note) ∧
    waiting {later40 with papers:=⟨some (ask 3 3),none,true⟩}=some (40,zero,zero) ∧
    waiting {later40 with papers:=⟨some (ask 2 2),none,true⟩}=some (40,note,note) ∧
    waiting {later40 with papers:=⟨some (ask 2 0),none,true⟩}=some (40,zero,zero) := by
  repeat' first | apply And.intro | rfl

def lost := {later40 with papers:=⟨some (ask 2 3),some paper,false⟩}
def ifAsked := {f with mode:=⟨.each,.onRequest⟩}
def final := {f with mode:=⟨.last,.always⟩}
def paperOnly := {later40 with papers:=⟨none,some paper,true⟩}

theorem insteadOf :
    waiting first40=some (40,both,zero) ∧
    waiting {first40 with answer:=none}=some (40,both,both) ∧
    waiting (submit 2 40 2 6 80 3)=some (40,both,note) ∧
    waiting {first40 with answer:=some (receipt 40 3)}=some (40,both,back) ∧
    waiting paperOnly=some (40,back,back) ∧
    check .ongoing final paperOnly=some (40,zero,zero) ∧
    check .ongoing final {paperOnly with paid:=pay 2 80 2}=some (0,back,back) ∧
    waiting lost=some (40,mark,mark) ∧
    check .atReceipt ifAsked lost=some (40,zero,zero) ∧
    check .ongoing ifAsked lost=some (40,zero,mark) ∧
    check .ongoing ifAsked {lost with answer:=some (receipt 40 4)}=
      some (40,zero,⟨false,false,true⟩) ∧
    check .ongoing ifAsked {lost with answer:=some {receipt 40 4 with lossMark:=true}}=
      some (40,zero,zero) := by
  repeat' first | apply And.intro | rfl

end Dogma.Bilateral.History.Papers.Later.Tests
