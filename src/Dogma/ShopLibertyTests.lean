import Dogma.ShopLiberty

set_option autoImplicit false
namespace Dogma.Shop.Liberty.Tests

def street : File := ⟨test 12,false,true,some true,20,14⟩
def bound : File := {street with agreed:=true}
def waiting : File := {bound with page:={test 12 with throughDay:=11}}
def request : Outstanding.Request := ⟨7,3,⟨20,10,.abstain,.shop 4 7,1⟩⟩

theorem losses :
    burden street=6 ∧ liberty street=some true ∧
    liberty {street with othersRespected:=none}=none ∧
    liberty {street with othersRespected:=some false}=some false ∧
    conclusion street=some .noAgreement ∧
    burden bound=6 ∧ conclusion bound=some breach ∧
    conclusion {bound with after:=22}=some breach ∧
    conclusion {bound with lawfulClause:=false}=some .competitionObstacle ∧
    conclusion {bound with page:=test 12 10 5}=some (.applies (restraint terms) .completed) ∧
    conclusion {bound with page:={test 12 with openings:=[]}}=
      some (.applies (restraint terms) .completed) := by decide

theorem still :
    continueDuty waiting request=true ∧
    continueDuty {waiting with page:={test 12 with throughDay:=3}} request=true ∧
    continueDuty {waiting with page:={test 12 with throughDay:=2}} request=false ∧
    continueDuty waiting {request with key:=4}=false ∧
    continueDuty waiting {request with deal:=8}=false ∧
    continueDuty waiting {request with body:={request.body with byWhom:=21}}=false ∧
    continueDuty waiting {request with body:={request.body with conduct:=.doAct}}=false ∧
    continueDuty waiting {request with body:={request.body with object:=.shop 5 7}}=false ∧
    continueDuty {waiting with page:={test 12 with throughDay:=11,complete:=false}} request=false ∧
    continueDuty {waiting with page:={test 13 with throughDay:=12}} request=false ∧
    continueDuty {waiting with page:={test 12 with throughDay:=11,openings:=[opening 12 10 4 7,opening 12 10 4 7]}} request=true := by decide

end Dogma.Shop.Liberty.Tests
