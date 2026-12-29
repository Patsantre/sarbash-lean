import Dogma.FactoryRangePreparation
import Dogma.ProductionAccessTests


set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
namespace Dogma.Injury.Production.FactoryRange.Tests
open Plan
open Redress.Fault.Trials (day)
open Production.Trials (job lathe ally)
open Supply.Tests (machine delivered examine)
open Supply (File assess resources)
open Obligations.Damages (Trading)


def order12 := {machine with ordinary := Trading.mk (3*4) 0 0 0}
def brief := {lathe with holder := 5, untilTime := day 4}
def shortAccess := {order12 with equipment := [brief]}

theorem replay :
    Supply.good shortAccess = true ∧ Supply.full shortAccess = true ∧
    volume shortAccess.duty shortAccess.due shortAccess.delivery = 0 ∧
    examine shortAccess = .unresolved ∧ assess shortAccess (day 4) = .prevented (day 4) ∧
    run (day 7) [] (resources shortAccess) shortAccess.job [] = true ∧
    shortAccess.ordinary.shortfall = 12 ∧ Supply.loss shortAccess = none ∧
    Supply.loss {shortAccess with equipment := [{brief with untilTime := day 3}]} = none ∧
    Supply.loss {shortAccess with equipment := []} = some 12 ∧
    loss shortAccess = some 12 := by decide

theorem noSchedule : (∀ ms, ¬ Covers (day 7) [] [brief] job ms) ∧
    Covers (day 7) [] (resources shortAccess) job [] :=
  ⟨(consequence shortAccess 12 (by decide)).2.1, continuous shortAccess (by decide) rfl⟩



theorem oneFact :
    let tickLater := {shortAccess with equipment := [{brief with fromTime := ⟨3,1⟩}]}
    let longer := {shortAccess with equipment := [{brief with untilTime := day 6}]}
    let empty := {shortAccess with equipment := [{brief with untilTime := day 3}]}
    Supply.loss tickLater = some 12 ∧ assess tickLater (day 4) = .prevented (day 4) ∧
    actual tickLater = .shortage (day 3) ∧ loss tickLater = some 12 ∧
    actual longer = .ready [] ∧ loss longer = none ∧
    Supply.full empty = false ∧ loss empty = none := by decide

def tailFrom (t : Moment) := {brief with fromTime := t, untilTime := day 6}
def middle := {shortAccess with equipment := [brief,tailFrom (day 5)]}
def beginning := {order12 with equipment := [tailFrom (day 4)]}
def ending := {shortAccess with equipment := [{brief with untilTime := day 5}]}
def joint := {middle with equipment := [brief,tailFrom (day 4)]}



def Case12 (f : File) (d : Moment) : Prop :=
  actual f = .shortage d ∧ preparation f = .prevented d ∧ assess f d = .prevented d ∧
    forecast f d = .supported 12 ∧ Without f ∧ With f ∧
    ∀ n, loss f = some n ↔ n = 12

theorem case12 (f : File) (d : Moment) (p : Terms f)
    (r : Received f.duty d f.delivery 0) (e : actual f = .shortage d)
    (v : f.ordinary.expectedRevenue + f.ordinary.actualCosts =
      f.ordinary.expectedCosts + f.ordinary.actualRevenue + 12) : Case12 f d := by
  obtain ⟨_,a,b⟩ := window _ p.1
  have ok : Correct f.seen f.pact f.equipment f.job (actual f) := solved _ _ _ _ a b
  rw [e,Correct] at ok
  have found := (twelveAt f d ok.1 r).mpr ⟨p,v⟩
  obtain ⟨_,_,t,eq,_,x,y⟩ := (selected ..).mp found
  rw [e] at eq
  cases eq
  obtain ⟨_,no,yes⟩ := consequence _ _ found
  exact ⟨e,by simp [preparation,e,x],x,y,no,yes,fun n => by rw [found]; simp [eq_comm]⟩

theorem three :
    Case12 middle (day 4) ∧ Case12 beginning (day 3) ∧ Case12 ending (day 5) ∧
    Case12 shortAccess (day 4) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply case12
  all_goals first | exact Received.start | unfold Terms; decide | decide

theorem oldBoundary :
    Supply.loss middle = none ∧ Supply.loss beginning = some 12 ∧ Supply.loss ending = none ∧
    assess ending (day 4) = .unresolved ∧ assess ending (day 5) = .prevented (day 5) ∧
    assess ending (day 6) = .unresolved ∧ gap (day 7) [] [] job (day 6) = false := by decide


theorem seam :
    let delayed := {joint with equipment := [brief,tailFrom ⟨4,1⟩]}
    assess joint (day 4) = .unresolved ∧ actual joint = .ready [day 4] ∧
    preparation joint = .supported 12 ∧ loss joint = none ∧
    actual delayed = .shortage (day 4) ∧ loss delayed = some 12 ∧
    loss {joint with switches := [day 4,day 4]} = none ∧
    loss {middle with switches := [day 5,day 4]} = some 12 ∧
    actual {joint with equipment := [tailFrom (day 4),brief,brief]} = .ready [day 4] := by
  decide

theorem assembled : Covers (day 7) [] joint.equipment job [day 4] ∧ loss joint = none := by
  have h : Covers (day 7) [] joint.equipment job [day 4] :=
    (adjacent (day 7) [] joint.equipment job (day 4) [] []).mpr
      ⟨(covered ..).mp (by decide),(covered ..).mp (by decide)⟩
  exact ⟨h,alternative joint _ h⟩


theorem figures :
    let zero := {order12 with ordinary := ⟨12,0,12,0⟩}
    let ten := {order12 with ordinary := ⟨12,2,0,0⟩}
    let five := {order12 with ordinary := ⟨12,12,0,5⟩}
    let net12 := {shortAccess with ordinary := ⟨30,8,15,5⟩}
    Supply.loss order12 = some 12 ∧ loss order12 = some 12 ∧
    Supply.loss zero = some 0 ∧ loss zero = some 0 ∧
    Supply.loss ten = some 10 ∧ loss ten = some 10 ∧
    Supply.loss five = some 5 ∧ loss five = some 5 ∧
    Value.profit .feasible five.ordinary true 0 = 5 ∧
    Value.profit .feasible ⟨12,12,0,0⟩ true 0 = 0 ∧
    loss net12 = some 12 ∧ loss {net12 with ordinary := ⟨30,9,15,5⟩} = some 11 := by decide

theorem delivery :
    let onTime := delivered 11 5 0
    let late := delivered 11 5 1
    let elsewhere := delivered 11 4 0
    let otherDeal := {onTime with deal := 8}
    let otherDebtor := {onTime with what := ⟨7,8,5,.thing 11,1⟩}
    Supply.loss {order12 with delivery := [onTime]} = none ∧
    Supply.loss {order12 with delivery := [late]} = some 12 ∧
    Supply.loss {order12 with delivery := [elsewhere]} = some 12 ∧
    Supply.loss {order12 with delivery := [otherDeal]} = some 12 ∧
    Supply.loss {order12 with delivery := [otherDebtor]} = some 12 ∧
    loss {order12 with delivery := [onTime]} = none ∧
    loss {order12 with delivery := [late]} = some 12 ∧
    loss {order12 with delivery := [elsewhere]} = some 12 ∧
    loss {order12 with delivery := [otherDeal]} = some 12 ∧
    loss {order12 with delivery := [otherDebtor]} = some 12 := by decide



theorem lateBridge :
    let late := delivered 11 5 1
    let overlap := {shortAccess with delivery := [late]}
    let exactJoin := {shortAccess with delivery := [{late with time := day 4}]}
    let missed := {shortAccess with delivery := [{late with time := ⟨4,1⟩}]}
    volume overlap.duty overlap.due overlap.delivery = 0 ∧
    assess overlap (day 4) = .prevented (day 4) ∧ forecast overlap (day 4) = .supported 12 ∧
    loss overlap = none ∧ loss exactJoin = none ∧ loss missed = some 12 ∧
    loss {shortAccess with delivery := [{late with time := day 6}]} = some 12 := by decide

theorem evidence :
    let partialFile := {order12 with complete := false}
    let unknown := {order12 with tradeKnown := ⟨7,1⟩}
    let faulty := {shortAccess with pact := [{ally with known := day 1}]}
    Supply.loss partialFile = none ∧ Supply.loss unknown = none ∧
    examine partialFile = .unresolved ∧ examine order12 = .prevented (day 3) ∧
    loss partialFile = none ∧ loss unknown = none ∧
    loss {shortAccess with exhaustive := false} = none ∧
    loss {shortAccess with inputs := false} = none ∧
    loss {shortAccess with seen := day 5} = none ∧
    loss {shortAccess with delivery := [delivered 11 4 1,delivered 11 4 1]} = none ∧
    loss {shortAccess with due := ⟨3,1⟩} = none ∧
    loss {shortAccess with duty := Supply.Tests.order 12} = none ∧
    evaluate faulty.job faulty.seen faulty.pact faulty.equipment [] true (day 4) faulty.ordinary =
      .prevented (day 4) ∧
    preparation faulty = .unresolved ∧ loss faulty = none ∧
    preparation {joint with complete := false} = .supported 12 := by decide

def agreementOnly := {order12 with pact := [ally]}
def collaboration := {agreementOnly with equipment := [brief,{lathe with fromTime := day 4}]}
def twoPacts := {agreementOnly with
  equipment := [lathe]
  pact := [{ally with expires := day 4},{ally with signed := day 4}]}



theorem preparationCases :
    arranged order12 = false ∧ forecast order12 (day 3) = .supported 12 ∧
    arranged agreementOnly = true ∧ preparation agreementOnly = .prevented (day 3) ∧
    loss agreementOnly = some 12 ∧ Supply.loss (raw agreementOnly 12 []) = none ∧
    arranged joint = false ∧ preparation joint = .supported 12 ∧
    arranged collaboration = true ∧ preparation collaboration = .supported 12 ∧
    loss collaboration = none ∧ Supply.loss (raw collaboration 12 [day 4]) = some 12 ∧
    loss (raw collaboration 12 [day 4]) = none ∧
    preparation {collaboration with pact := []} = .prevented (day 4) ∧
    loss {collaboration with pact := []} = some 12 ∧
    preparation {collaboration with pact := [{ally with accepted := false}]} = .unresolved ∧
    loss {collaboration with pact := [{ally with accepted := false}]} = none := by decide



theorem contractualSeam :
    let gapInPact := {twoPacts with pact := [{ally with expires := day 4},
      {ally with signed := ⟨4,1⟩}]}
    let threePacts := {twoPacts with pact := [{ally with signed := day 4,expires := day 5},
      {ally with expires := day 4},{ally with signed := day 5}]}
    actual twoPacts = .ready [day 4] ∧ preparation twoPacts = .supported 12 ∧
    loss twoPacts = none ∧ actual gapInPact = .shortage (day 4) ∧
    loss gapInPact = some 12 ∧ actual threePacts = .ready [day 4,day 5] ∧
    loss threePacts = none := by decide

end Dogma.Injury.Production.FactoryRange.Tests
