import Dogma.PleaRestrictionFile
import Dogma.PleaBargainTests
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2700000
namespace Dogma.Personal.Plea.Bargain.Signed.Trial
open Promise.Window (names)
open Obligations.Surety (DebtorPosition)
def sale := Tests.contract {Tests.sale with price:=80} 80
def few := {sale with record:={sale.record with events:=[Tests.got 68]}}
def cap (n : Nat) : Page := ⟨ref few names,[⟨some 8,n⟩]⟩
def complete (p : Page) := EvidenceFile.presented p (p.target.creditor,p) (p.target.surety,p)
def paper := complete (cap 10)
def see (v : View) (n : Nat) (c := names) (d := paper) (s := DebtorPosition.silent) :=
  answer few c v d s n
def renumber := {names with guaranty:={names.guaranty with id:=101}}
def another := {names with guaranty:={names.guaranty with surety:=3}}
def both := {another with guaranty:={another.guaranty with id:=101}}

theorem election :
    names.guaranty.id=100 ∧ names.guaranty.surety=2 ∧
    see .clause 10=some ⟨8,10,10,false,70⟩ ∧
    see .clause 11=none ∧ see .combined 11=some ⟨8,11,12,true,69⟩ ∧
    see .combined 12 names paper .admittedDebt=some ⟨8,12,12,true,68⟩ ∧
    see .clause 11 names (.absent (ref few names))=some ⟨8,11,12,false,69⟩ ∧
    see .clause 11 names .pending=none := by
  repeat' first | apply And.intro | rfl

theorem otherDeal :
    submit few both .clause (asText (cap 10).restrictions) .silent 0=some ⟨8,0,10,false,80⟩ ∧
    see .clause 0 renumber=none ∧ see .clause 0 another=none ∧
    see .clause 0 both=none ∧ see .combined 0 both=none ∧
    see .clause 0 both (complete {cap 10 with target:=ref few both})=some ⟨8,0,10,false,80⟩ ∧
    see .clause 0 both (.absent (ref few names))=none ∧
    see .clause 0 both (.absent (ref few both))=some ⟨8,0,12,false,80⟩ ∧
    see .combined 10 names (.presented (cap 10) (1,cap 10) (2,cap 11))=none ∧
    see .combined 10 names (.presented (cap 10) (1,cap 10) (3,cap 10))=none ∧
    see .clause 10 names (complete {cap 10 with target:={ref few names with
      foundation:={(ref few names).foundation with deal:=12}}})=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Plea.Bargain.Signed.Trial
