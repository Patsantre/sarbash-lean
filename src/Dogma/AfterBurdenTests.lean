import Dogma.AfterBurdenCourse
import Dogma.GuaranteeInitiativeTests

set_option autoImplicit false
namespace Dogma.Guarantee.Main.AfterBurden.Example
open Initiative (Outlay)
open Initiative.Trial (charge)

def pos (i : Nat) : Moment := ⟨2,i⟩
def later : Course := {Initiative.Trial.record with back := {Initiative.Trial.record.back with time := pos 6}}
def step : Position := ⟨16,7,11,2,1,11,.damages,Autonomy.docs,true⟩
def refund (n : Nat) : Item Refund := ⟨17,7,pos 7,⟨12,1,2,.money 1,n,true⟩⟩
def waiting : History := ⟨front later,step,{},none,none,none⟩
def quiet : History :=
  {waiting with
    events := {back := some later.back}, finding := some .unjustifiedCall,
    rule := some Cases.terms, funding := some Cases.fee}
def suit : History := {quiet with events := {quiet.events with filing := some (pos 5)}}
def costs : History := {suit with events := {suit.events with fee := some charge}}
def withReturn (h : History) (r : Item Refund) :=
  {h with events := {h.events with recovery := some r}}
def journey := withReturn costs (refund 30)

def moved : Shift := ⟨2,1,pos 2⟩
def first : Report := ⟨moved,true,true,none,0,100,0,0,0,none,none⟩
def idle : Report := ⟨moved,true,true,none,0,60,40,0,40,some 3,some 40⟩
def prior : Report := {idle with filing := some (pos 5),initiation := 6}
def last : Report := {prior with recovered := 30,remaining := 10,available := some 10}



theorem interval :
    belongs later = true ∧ reimbursed later = true ∧
    motion step later.back (pos 5) = Initiative.Trial.motion ∧
    Initiative.start later Initiative.Trial.motion = false ∧
    Initiative.spent later Initiative.Trial.motion charge = false ∧
    filed waiting.opening step (pos 5) (pos 5) = true ∧
    filed waiting.opening step (pos 2) (pos 5) = false ∧
    shift waiting.opening (pos 1) = none ∧
    kept waiting.opening step = true ∧
    mayDefend waiting.opening step (pos 1) = false ∧
    shift waiting.opening (pos 2) = some moved ∧
    mayDefend waiting.opening step (pos 2) = true ∧
    evaluate waiting (pos 6) = some first := by
  repeat' first | apply And.intro | rfl

theorem timeline :
    evaluate journey (pos 1) = none ∧
    evaluate journey (pos 2) = some first ∧
    evaluate journey (pos 3) = some first ∧
    evaluate journey (pos 4) = some {first with initiation := 6} ∧
    evaluate journey (pos 5) = some {first with filing := some (pos 5),initiation := 6} ∧
    evaluate journey (pos 6) = some prior ∧
    evaluate journey (pos 7) = some last ∧
    complete journey (pos 6) = none := by
  repeat' first | apply And.intro | rfl

theorem concrete :
    complete journey (pos 7) = some (last,pos 5,charge,later.back,refund 30) := by rfl

theorem actors :
    journey.opening.payment.what.guarantor = 3 ∧
    journey.opening.payment.what.beneficiary = 1 ∧
    journey.position.claimant = 2 ∧ journey.position.respondent = 1 ∧
    charge.what.byWhom = 2 ∧ later.back.what.fromParty = 2 ∧ later.back.what.toParty = 3 ∧
    (refund 30).what.fromParty = 1 ∧ (refund 30).what.toParty = 2 ∧
    last.bank + later.back.what.amount = 100 ∧ (refund 30).what.amount + last.remaining = 40 ∧
    last.bank = 60 ∧ last.remaining = 10 ∧ last.initiation = 6 ∧ last.financing = some 3 := by
  obtain ⟨_,g,b,_,_,p,q,_,fee,_,_,x,y,r,u,_,_,v,w,_⟩ := full_course concrete
  exact ⟨g,b,p,q,fee,x,y,r,u,v,w,rfl,rfl,rfl,rfl⟩

def changeFee (f : Item Outlay) := {costs with events := {costs.events with fee := some f}}

theorem available_without_suit :
    evaluate quiet (pos 6) = some idle ∧
    evaluate suit (pos 6) = some {idle with filing := some (pos 5)} ∧
    evaluate costs (pos 6) = some prior ∧
    evaluate {costs with events := {costs.events with filing := none}} (pos 6) =
      some {idle with initiation := 6} ∧
    evaluate (changeFee {charge with what := {charge.what with paid := false}}) (pos 6) =
      some {idle with filing := some (pos 5)} ∧
    evaluate (withReturn quiet (refund 30)) (pos 7) =
      some {last with filing := none,initiation := 0} := by
  repeat' first | apply And.intro | rfl

theorem conditions :
    evaluate {quiet with position := {step with disputes := false}} (pos 6) =
      some {idle with defense := false} ∧
    evaluate {quiet with position := {step with plea :=
      {step.plea with principalPlea := false}}} (pos 6) =
      some {idle with retained := false,defense := false} ∧
    evaluate {quiet with position := {step with plea :=
      {step.plea with source := .internal}}} (pos 6) =
      some {idle with retained := false,defense := false} ∧
    evaluate {quiet with finding := none} (pos 6) = some {idle with available := none} ∧
    evaluate {quiet with finding := some .lateDelivery} (pos 6) = some {idle with available := none} ∧
    evaluate {costs with rule := none} (pos 6) = some {prior with available := none} ∧
    evaluate {quiet with rule := some {Cases.terms with kind := .sale}} (pos 6) =
      some {idle with available := none} ∧
    evaluate {quiet with rule := some {Cases.terms with available := 0}} (pos 6) =
      some {idle with available := some 0} ∧
    evaluate {quiet with funding := none} (pos 6) = some {idle with financing := none} ∧
    evaluate {quiet with funding := some {Cases.fee with causal := false}} (pos 6) =
      some {idle with financing := some 0} := by
  repeat' first | apply And.intro | rfl

theorem independent :
    Autonomy.outcomes .text step.plea 100 = [(true,100)] ∧
    Autonomy.outcomes .text {step.plea with clause := [11]} 100 = [(true,0)] ∧
    kept waiting.opening {step with plea := {step.plea with clause := [11]}} = true ∧
    evaluate {waiting with opening := {waiting.opening with payment :=
      {later.payment with what := {later.payment.what with received := false}}}} (pos 2) = none := by
  repeat' first | apply And.intro | rfl


def testReturn (r : Item Refund) := evaluate (withReturn costs r) (pos 7)
def rep := refund 30
def testBack (b : Item Refund) :=
  evaluate {costs with events := {costs.events with back := some b}} (pos 6)

theorem attacks :
    evaluate {costs with position := {step with claimant := 3}} (pos 6) = none ∧
    evaluate {costs with position := {step with respondent := 3}} (pos 6) = none ∧
    mayDefend costs.opening {step with payment := 8} (pos 6) = false ∧
    evaluate {costs with position := {step with payment := 8}} (pos 6) = none ∧
    evaluate {costs with position := {step with debt := 12}} (pos 6) = none ∧
    evaluate (changeFee {charge with what := {charge.what with byWhom := 1}}) (pos 6) = none ∧
    evaluate (changeFee {charge with what := {charge.what with motion := 17}}) (pos 6) = none ∧
    evaluate (changeFee {charge with what := {charge.what with asset := .money 2}}) (pos 6) = none ∧
    evaluate (changeFee {charge with time := pos 2}) (pos 6) = none ∧
    evaluate (changeFee {charge with time := pos 6}) (pos 6) = none ∧
    evaluate (changeFee {charge with uid := 12}) (pos 6) = none ∧
    testBack {later.back with what := {later.back.what with fromParty := 1}} = none ∧
    testBack {later.back with what := {later.back.what with toParty := 1}} = none ∧
    testBack {later.back with what := {later.back.what with received := false}} =
      some {first with filing := some (pos 5), initiation := 6} := by
  repeat' first | apply And.intro | rfl

theorem returned_cash :
    testReturn {rep with what := {rep.what with fromParty := 3}} = none ∧
    testReturn {rep with what := {rep.what with toParty := 3}} = none ∧
    testReturn {rep with what := {rep.what with payment := 11}} = none ∧
    testReturn {rep with what := {rep.what with asset := .money 2}} = none ∧
    testReturn {rep with deal := 5} = none ∧
    testReturn {rep with uid := 15} = none ∧
    testReturn {rep with time := pos 6} = none ∧
    testReturn {rep with time := pos 8} = some prior ∧
    testReturn {rep with what := {rep.what with received := false}} = some prior ∧
    evaluate (withReturn waiting rep) (pos 7) = none ∧
    evaluate costs (pos 7) = some prior ∧
    testReturn (refund 0) = none ∧
    testReturn (refund 40) = some {prior with recovered := 40,remaining := 0,available := some 0} ∧
    testReturn (refund 41) = none ∧
    evaluate {journey with rule := none} (pos 7) = some {last with available := none} := by
  repeat' first | apply And.intro | rfl


theorem allocation :
    possible later Cases.action quiet.rule quiet.funding 30 = some ⟨60,30,10,3⟩ ∧
    evaluate costs (pos 7) = some prior ∧ prior.remaining = 40 ∧
    evaluate journey (pos 7) = some last ∧ last.remaining = 10 ∧
    evaluate {journey with rule := some {Cases.terms with available := 35}} (pos 7) =
      some {last with available := some 5} ∧
    evaluate {journey with rule := some {Cases.terms with available := 20}} (pos 7) =
      some {last with available := some 0} ∧
    possible later Cases.action (some {Cases.terms with available := 20}) quiet.funding 30 =
      none := by
  repeat' first | apply And.intro | rfl

def old : History := {journey with events := entries (pos 5) charge Initiative.Trial.record.back rep}
def around : History :=
  {journey with events := entries (pos 5) charge {later.back with time := pos 4} rep}
def one : Item Outlay := {charge with what := {charge.what with amount := 1}}

theorem strict_order :
    complete old (pos 7) = some (last,pos 5,charge,Initiative.Trial.record.back,rep) ∧
    Initiative.start Initiative.Trial.record Initiative.Trial.motion = true ∧
    Initiative.spent Initiative.Trial.record Initiative.Trial.motion charge = true ∧
    complete around (pos 7) =
      some (last,pos 5,charge,{later.back with time := pos 4},rep) ∧
    Initiative.start {later with back := {later.back with time := pos 4}}
      Initiative.Trial.motion = true ∧
    Initiative.spent {later with back := {later.back with time := pos 4}}
      Initiative.Trial.motion charge = false ∧
    evaluate (changeFee one) (pos 6) = some {prior with initiation := 1} := by
  repeat' first | apply And.intro | rfl


theorem no_prediction :
    ¬ ∃ predict : Report → Nat, ∀ h x y, evaluate h (pos 6) = some x →
      evaluate h (pos 7) = some y → predict x = y.remaining := by
  rintro ⟨predict,law⟩
  have a : predict prior = 40 := law costs prior prior rfl rfl
  have b : predict prior = 10 := law journey prior last rfl rfl
  omega



theorem no_tariff :
    ¬ ∃ tariff : Option Moment → Option Nat → Nat, ∀ h z,
      evaluate h (pos 6) = some z → tariff z.filing z.available = z.initiation := by
  rintro ⟨tariff,law⟩
  have a : tariff (some (pos 5)) (some 40) = 0 :=
    law suit {idle with filing := some (pos 5)} rfl
  have b : tariff (some (pos 5)) (some 40) = 6 := law costs prior rfl
  omega

theorem distinct_burdens :
    maySeek first 1 = false ∧ first.defense = true ∧
    maySeek idle 40 = true ∧ maySeek idle 41 = false ∧ idle.filing = none ∧
    maySeek {idle with available := none} 1 = false ∧
    maySeek {idle with defense := false} 1 = false ∧
    maySeek prior 40 = true ∧ maySeek last 10 = true ∧ maySeek last 11 = false ∧
    burden idle = 40 ∧ burden {idle with filing := some (pos 5)} = 40 ∧
    burden prior = 46 ∧ burden last = 16 ∧
    includingFinance prior = some 49 ∧ includingFinance last = some 19 ∧
    includingFinance {last with financing := none} = none := by
  repeat' first | apply And.intro | rfl

theorem effective_return :
    burden last + last.recovered = burden prior ∧
    burden last < burden prior ∧ last.bank = prior.bank := by
  have m := change (h := journey) (k := journey) (t := pos 6) (u := pos 7)
    (x := prior) (y := last) rfl rfl rfl
  exact ⟨m.2.2 rfl rfl, m.1.mpr (by decide),rfl⟩

end Dogma.Guarantee.Main.AfterBurden.Example
