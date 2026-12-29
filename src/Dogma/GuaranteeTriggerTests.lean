import Dogma.GuaranteeTrigger
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
namespace Dogma.Guarantee.Call.Trigger.Trial
open Guarantee.Review (old)
def c : Context := ⟨builder,Guarantee.order,[],.yes,.yes,.no,.no,⟨8,2⟩⟩
def a : Other := ⟨7,1,33,⟨8,2⟩,50,30,.yes⟩
def credit (n i : Nat) : Item Dogma.Delivery := ⟨27,7,⟨8,i⟩,⟨11,2,1,.money 1,n⟩⟩
def x := {Unified.audit with stamps:=[old,Unified.eight]}
def check (m : Context) (w := Cause.defaulted) (b:=a) :=
  Trigger.compare x Call.amended Recourse.order Recourse.time m b w
def ok := {c with receipts:=[credit 100 2]}
def gone := {ok with basis:=.no,noObjections:=.yes}
def seen (m : Context) := (check m).1
theorem amount :
    seen c=some .yes ∧ seen {c with receipts:=[credit 40 2]}=some .yes ∧
    seen {c with receipts:=[credit 100 3]}=some .yes ∧
    seen {c with receipts:=[{credit 100 1 with what:={(credit 100 1).what with recipient:=9}}]}=some .yes ∧
    seen {c with due:=⟨9,2⟩}=some .unknown ∧ seen {c with complete:=.unknown}=some .unknown ∧
    seen {c with receipts:=[credit 40 1, credit 60 2]}=some .conflict ∧
    seen {c with request:={Guarantee.order with contract:=8}}=none ∧ seen ok=some .no := by
  repeat' first | apply And.intro | rfl

theorem quality :
    (check c .defective).1=some .no ∧ (check ok .defective).1=some .no ∧
    (check {ok with qualityDefect:=.unknown} .defective).1=some .unknown ∧
    (check {ok with qualityDefect:=.yes} .defective).1=some .yes ∧
    (check {ok with qualityDefect:=.yes}).1=some .no := by
  repeat' first | apply And.intro | rfl

theorem risk :
    (check ok (.another 33)).1=some .yes ∧ (check ok (.another 34)).1=some .unknown ∧
    (check ok (.another 33) {a with actual:=50}).1=some .no ∧
    (check ok (.another 33) {a with caused:=.no}).1=some .no ∧
    (check ok (.another 33) {a with person:=2}).1=some .unknown ∧
    (check ok (.another 33) {a with contract:=8}).1=some .unknown ∧
    (check ok (.another 33) {a with date:=⟨9,2⟩}).1=some .unknown := by
  repeat' first | apply And.intro | rfl

theorem apart :
    check c=(some .yes,.yes,.no,some (0,0,100)) ∧
    check gone=(some .no,.no,.yes,some (0,0,100)) ∧
    check {gone with complete:=.conflict}=(some .conflict,.no,.yes,some (0,0,100)) ∧
    (Trigger.compare {x with stamps:=[old,{Unified.eight with particulars:=false}]}
      Call.amended Recourse.order Recourse.time c a .defaulted).2.2.2=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Call.Trigger.Trial
