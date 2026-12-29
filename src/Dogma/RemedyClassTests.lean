import Dogma.RemedyClassShare
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Guarantee.Main.Scope.Trial
open Initiative.Trial (record motion)
open Initiative.Limit (page copy)
def file (k : Nat) : Matter Nat :=
  ⟨k,copy bank,[Issuance.sealed (page (copy bank))],100,1,Initiative.Trial.record.base.debt,
    Initiative.Trial.record.base.breach,Initiative.Trial.record.request,Initiative.Trial.record.claim,Initiative.Trial.record.payment,Initiative.Trial.record.back,Initiative.Trial.record.cut⟩
def grant (k : Nat) : Provision Nat := ⟨k,.unjustifiedCall,.damages,60⟩
def book := some [grant 91,grant 92]
def transfer (n : Nat) : Item Repayment := ⟨19,7,⟨2,6⟩,⟨16,12,⟨11,1,2,.money 1,n⟩,true⟩⟩
def collect := credit (file 91) motion book (grant 91) Cases.fee
theorem matching :
    consult (file 91) motion book=some [grant 91] ∧
    consult (file 92) motion book=some [grant 92] ∧
    consult (file 91) motion (some [grant 92])=some [] ∧
    consult (file 91) motion none=none ∧
    consult (file 91) motion (some [])=some [] ∧
    assess (file 92) motion book (grant 91) Cases.fee 1=none ∧
    consult (file 91) {motion with time:=⟨2,3⟩} book=none ∧
    consult {file 91 with marks:=[]} motion book=none := by
  repeat' first | apply And.intro | rfl
def zero := {grant 91 with available:=0}
theorem limits :
    assess (file 91) motion (some [zero]) zero Cases.fee 0=some ⟨60,0,40,3⟩ ∧
    assess (file 91) motion (some [zero]) zero Cases.fee 1=none ∧
    assess (file 91) motion (some []) zero Cases.fee 0=none ∧
    collect (transfer 39)=some ⟨60,39,1,3⟩ ∧
    collect (transfer 40)=some ⟨60,40,0,3⟩ ∧ collect (transfer 41)=none := by
  repeat' first | apply And.intro | rfl
def p := transfer 39
theorem actual :
    collect {p with time:=⟨2,5⟩}=none ∧ collect {p with time:=⟨2,7⟩}=none ∧
    collect {p with what:={p.what with received:=false}}=none ∧
    collect {p with what:={p.what with transfer:={p.what.transfer with giver:=3}}}=none ∧
    collect {p with what:={p.what with transfer:={p.what.transfer with recipient:=3}}}=none ∧
    collect {p with uid:=12}=none ∧ collect {p with deal:=5}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Main.Scope.Trial
