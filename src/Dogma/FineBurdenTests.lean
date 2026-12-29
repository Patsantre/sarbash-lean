import Dogma.FineBurden
import Dogma.FineRecordTests
set_option autoImplicit false
set_option maxRecDepth 51000
set_option maxHeartbeats 24000000
namespace Dogma.Forfeit.Court.Bench.Record.Burden.Tests
open Redress.Fault.Trials (day)
open Bench.Tests (suit proof)
open Writing.Trials (office)
open Law.File.Fine.Tests (sheet)
open Compensate.Tests (damage)
def fee := {suit with page:=sheet {office with tariff:=⟨800000,0,none⟩},original:=800000}
def dossier : File := ⟨fee,proof⟩
def million := {damage with units:=1000000}
def see (d : Option Exhibit) (c := fee) (n := 800000) :=
  consider text .preserve dossier c n d
def withLoss (l : Redress.Loss) (s := day 6) := see (some (l,s))
def separate := some (800000,(none : Option Nat))
theorem figures :
    see none=separate ∧ withLoss million=some (800000,some 200000) ∧
    withLoss {million with units:=800000}=some (800000,some 0) ∧
    withLoss {million with units:=799999}=some (800000,some 0) ∧
    withLoss {million with units:=800001}=some (800000,some 1) ∧
    withLoss million (day 7)=some (800000,some 200000) ∧
    withLoss million ⟨7,1⟩=separate ∧ withLoss million (day 4)=separate := by
  repeat' first | apply And.intro | rfl

theorem transfer :
    withLoss {million with linked:=false}=separate ∧
    withLoss {million with id:=90}=separate ∧
    withLoss {million with obligation:=8}=separate ∧
    withLoss {million with deal:=5}=separate ∧
    withLoss {million with currency:=5}=separate ∧
    withLoss {million with victim:=2}=separate ∧
    withLoss {million with responsibleFor:=3}=separate ∧
    see none {fee with filed:=⟨5,1⟩}=none ∧
    see (some (million,day 6)) fee 800001=none ∧
    see (some (million,day 6)) fee 799999=some (799999,some 200001) := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Court.Bench.Record.Burden.Tests
