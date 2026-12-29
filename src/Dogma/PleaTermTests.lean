import Dogma.PleaCatalogue
set_option autoImplicit false
namespace Dogma.Personal.Plea.Catalogue.Trial
def fragment : Writing := ⟨true,true,[⟨some 7,10⟩,⟨some 8,0⟩]⟩
def proposal := {fragment with surety:=false}

theorem restrictions :
    void .combined fragment=true ∧ void .combined proposal=false ∧
    void .combined (ban false)=false ∧ void .combined (ban true)=true ∧
    entitled .combined fragment 7 30 .admittedDebt=30 ∧
    entitled .clause fragment 7 30 .admittedDebt=10 ∧
    entitled .clause proposal 7 30 .admittedDebt=30 ∧
    entitled .clause fragment 7 10 .silent=10 ∧
    entitled .clause fragment 8 1 .silent=0 ∧
    entitled .clause fragment 9 30 .waivedObjections=30 ∧
    entitled .combined fragment 8 1 .waivedObjections=1 ∧
    entitled .personal fragment 8 1 .silent=0 := by decide

theorem election :
    oppose .combined fragment 7 30 .admittedDebt 0=some 0 ∧
    oppose .combined fragment 7 30 .admittedDebt 11=some 11 ∧
    oppose .clause fragment 7 30 .admittedDebt 11=none ∧
    oppose .combined fragment 7 30 .waivedObjections 30=some 30 ∧
    oppose .combined fragment 7 30 .silent 30=some 30 ∧
    oppose .combined fragment 7 30 .silent 31=none ∧
    oppose .combined fragment 7 0 .waivedObjections 1=none := by decide
end Dogma.Personal.Plea.Catalogue.Trial
