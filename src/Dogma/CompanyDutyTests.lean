import Dogma.CompanyDuty
set_option autoImplicit false
namespace Dogma.One.Company.Tests
open Priority

def reporting : Source :=
  ⟨8,17,⟨2,1⟩,⟨.manages,[20],[10],10,20,.information 31,1,true⟩⟩
def other := {reporting with what:={reporting.what with task:=.information 32}}
def member := {reporting with what:={reporting.what with role:=.member,members:=[10,20]}}
def missing := {member with what:={member.what with undertaken:=false}}
def whenAt : Moment := ⟨3,1⟩
def provision : Forfeit.Writing.Offer :=
  ⟨⟨10,true⟩,⟨20,true⟩,[(debt reporting,.missing)],.signed,.signed,false,⟨5,0,none⟩,true⟩

theorem origin :
    ask reporting gap .place whenAt=some (debt reporting,.consider (.reached .obligation (.resolved ⟨316,0⟩))) ∧
    consult reporting gap whenAt=true ∧ consult member gap whenAt=true ∧
    consult reporting gap ⟨2,0⟩=false ∧ consult missing gap whenAt=false ∧
    consult {reporting with what:={reporting.what with role:=.member}} gap whenAt=false ∧
    consult reporting {gap with otherLaw:=.unknown} whenAt=false ∧
    consult reporting {gap with specific:=.resolved ⟨4,1⟩} whenAt=false ∧
    consult reporting {gap with clashWithNature:=true} whenAt=false ∧
    consult (fromCash obligation) gap whenAt=true := by decide

def check (e : Source) := test e gap whenAt .missing .author
theorem sanction :
    check reporting provision .yes=some .effective ∧
    check reporting provision .unknown=some .unresolved ∧
    check reporting {provision with creditor:=⟨20,false⟩} .yes=some .notAgreed ∧
    check reporting {provision with form:=.oral,separate:=true} .yes=some .void ∧
    check reporting {provision with form:=.oral} .yes=none ∧
    check other provision .yes=some .notAgreed ∧
    test reporting gap whenAt .delay .author provision .yes=some .notAgreed ∧
    check missing provision .yes=none ∧
    test reporting {gap with otherLaw:=.excluded} whenAt .missing .author provision .yes=none := by
  repeat' first | apply And.intro | rfl
end Dogma.One.Company.Tests
