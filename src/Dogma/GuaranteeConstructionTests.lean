import Dogma.GuaranteeConstruction
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Settlement.Construction.Tests
open Call
def caseFile : Job :=
  ⟨Trial.main fixed,Trial.site.work,Trial.site.due,Trial.site.payment,builder,
   true,.applicant,Guarantee.order,amended,14,[]⟩
def back : Item Delivery := ⟨26,7,⟨8,2⟩,⟨11,2,1,.money 1,1⟩⟩
def read (j : Job) := ordinary j Recourse.order Recourse.time
def extra := {caseFile with sent:={amended with requested:=101}}
def choiceAt (v : Nomination) (who : Person) :=
  {caseFile with choice:=v,requested:={Guarantee.order with issuerChoice:=who}}
def returnedOne := {caseFile with credits:=[back]}
def bare := {caseFile with sent:=Call.file}

theorem claims :
    read caseFile=some (0,0,100) ∧
    read {caseFile with valid:=false}=some (0,0,100) ∧
    read (choiceAt .issuer 1)=some (0,0,100) ∧
    read (choiceAt .issuer 4)=none ∧ read (choiceAt .applicant 4)=some (0,0,100) ∧
    called bank (ask extra)=true ∧ ground extra=false ∧ read extra=none ∧
    ground bare=true ∧ read bare=none ∧
    read {caseFile with p:={caseFile.p with dispatched:=none}}=none ∧
    read {caseFile with advance:={caseFile.advance with what:={caseFile.advance.what with recipient:=3}}}=none ∧
    read {caseFile with advance:={caseFile.advance with time:=⟨9,1⟩}}=none ∧
    read {caseFile with event:=15}=none := by
  repeat' first | apply And.intro | rfl

theorem dates :
    ground returnedOne=false ∧ read returnedOne=none ∧
    statement returnedOne Recourse.order Recourse.time=(false,some Recourse.order,.ok (0,0,100)) ∧
    read {caseFile with credits:=[{back with time:=⟨9,1⟩}]}=none ∧
    ground {caseFile with credits:=[{back with time:=⟨9,2⟩}]}=true ∧
    read {caseFile with credits:=[{back with deal:=9}]}=some (0,0,100) ∧
    read {caseFile with credits:=[{back with what:={back.what with recipient:=3}}]}=some (0,0,100) ∧
    read {caseFile with credits:=[{back with deal:=9,uid:=18}]}=none ∧
    read {caseFile with credits:=[{back with deal:=9,uid:=Recourse.order.uid}]}=none ∧
    ordinary caseFile Trial.partialPay Recourse.time=some (60,60,40) := by
  repeat' first | apply And.intro | rfl

def payment (k : Key) := Ledger.money k 14 2 8 27
theorem reused :
    ordinary caseFile (payment 8) Recourse.time=none ∧
    ordinary caseFile (payment 18) Recourse.time=none ∧
    ordinary caseFile (payment 9) Recourse.time=some (73,73,27) ∧
    statement caseFile (payment 8) Recourse.time=(true,some (payment 8),.ok (73,73,27)) ∧
    ordinary {caseFile with credits:=[{back with deal:=9}]} (payment 26) Recourse.time=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Settlement.Construction.Tests
