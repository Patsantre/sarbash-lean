import Dogma.SecondarySuretyFlow
import Dogma.SecondaryReturnTests
set_option autoImplicit false
set_option maxHeartbeats 8100000
namespace Dogma.Personal.Transfer.SuretyOutcome.Tests
open Secondary.Triangle
open Secondary.Triangle.Tests (cash money paidMain claim)
open Secondary.Means.Instant.Presentation.Prefix.Tests (book first nextPayment)
open Secondary.Trials (debt due)

def guarantor : Instrument := {bank with debtor:=2,creditor:=1,surety:=3}
def togetherPlan : Cover :=
  ⟨guarantor,debt 100,⟨due,some 15,some 76⟩,.yes,.yes,.literal,[]⟩
def extra : Cover := {togetherPlan with i:={guarantor with route:=.subsidiary}}

def paid (n : Nat) (last := 36) : Payment :=
  let u := book [first,nextPayment 13]
  let r := {u.relation with basis:=.security true}
  ⟨claim {u with relation:=r} 47,[paidMain last],money n,⟨10,1⟩,.yes⟩
def previous (n : Nat) (last := 36) : Joint :=
  ⟨⟨1,0⟩,[cash 10 2 40 2 0,cash 11 2 13 6 4,paidMain last],money n,⟨10,1⟩,.yes,.yes⟩
def expected (n : Nat) : Result :=
  ⟨11-n,{debt n with creditor:=3},⟨due,some 15,some 76⟩,⟨9,5⟩⟩
def byOrder (n : Nat) := subsidiary extra (paid n)
def jointResult (n : Nat) := joint togetherPlan (previous n)
def exceptional (status : Dogma.Evidence) :=
  {extra with rules:=[⟨100,.statute,.title,true,status⟩]}

theorem sameClaim :
    consequence (paid 80)=some (.security 11) ∧
    ledger (paid 80) 100=some ⟨100,53,36,80,11,0,69⟩ ∧
    byOrder 80=some (expected 11) ∧ byOrder 7=some (expected 7) ∧
    jointResult 80=some (expected 11) ∧ jointResult 7=some (expected 7) ∧
    jointResult 11=byOrder 11 ∧ jointResult 12=byOrder 12 ∧
    consequence (paid 80 47)=some .exhausted ∧
    subsidiary extra (paid 80 47)=none ∧ joint togetherPlan (previous 80 47)=none ∧
    subsidiary togetherPlan (paid 80)=none ∧ joint extra (previous 80)=none ∧
    subsidiary (exceptional .yes) (paid 80)=none ∧ subsidiary (exceptional .unknown) (paid 80)=none ∧
    subsidiary (exceptional .no) (paid 80)=byOrder 80 := by
  repeat' first | apply And.intro | rfl

def changed (i : Instrument) := subsidiary {extra with i:=i} (paid 80)
def cap (n : Nat) :=
  joint {togetherPlan with i:={guarantor with totalPaymentLimit:=some n}} (previous 80)
def shifted (n : Nat) := {money 80 with what:={(money 80).what with recipient:=n}}

theorem controls :
    cap 10=none ∧ cap 11=jointResult 80 ∧
    joint togetherPlan {previous 80 with previous:=[paidMain 10,paidMain 10]}=none ∧
    joint togetherPlan {previous 80 with previous:=[cash 42 2 10 9 4]}=none ∧
    joint togetherPlan {previous 80 with previous:=[cash 55 2 10 9 5]}=none ∧
    joint togetherPlan {previous 80 with complete:=.unknown}=none ∧
    joint togetherPlan {previous 80 with payable:=.unknown}=none ∧
    joint togetherPlan {previous 80 with actual:=shifted 2}=none ∧
    subsidiary extra {paid 80 with actual:=shifted 2}=none ∧
    subsidiary extra {paid 80 with cut:=⟨9,4⟩}=none ∧
    subsidiary extra {paid 80 with cut:=⟨9,5⟩}=byOrder 80 ∧
    subsidiary {extra with original:={debt 100 with source:=5}} (paid 80)=none ∧
    subsidiary {extra with enabled:=.unknown} (paid 80)=none ∧
    changed {extra.i with route:=.agreedOrder}=none ∧
    changed {extra.i with activeOn:=fun n => n != 6}=none ∧
    changed {extra.i with activeOn:=fun n => n != 9}=none ∧
    changed {extra.i with covers:=fun _ => false}=none ∧
    changed {extra.i with surety:=4}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.SuretyOutcome.Tests
