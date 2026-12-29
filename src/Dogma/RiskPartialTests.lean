import Dogma.RiskPartialTitle
set_option autoImplicit false
set_option maxHeartbeats 18500000
set_option maxRecDepth 28000
namespace Dogma.Indemnify.Title.Partial.Tests
open Indemnify.Trials (window)
open Title.Trials (x act fund pay)
def partialFile := rated x (.fraction 10000 (some 60))
def first := fund 10 1 40
def second := fund 10 2 20
def extra := fund 10 3 10
def all := [first,second,extra,pay 10 4 2 40,pay 10 5 1 60]
def observe (es : List (Item Delivery)) (p := Extent.proportional) :=
  (run partialFile act p window es).map Prod.snd
def pass (p : Extent) es e :=
  (last partialFile act p window es e).map fun z =>
    (z.acquired.b.debtor,z.acquired.b.creditor,z.acquired.b.units,z.prior.b.units)

theorem ceiling :
    review partialFile .proportional window all=none ∧
    observe all=some ⟨0,0,40,60,60,10⟩ ∧
    observe (all++[fund 11 1 60,pay 11 2 1 100])=some ⟨0,0,40,60,60,170⟩ ∧
    observe [first,second,extra]=some ⟨40,60,0,0,60,10⟩ ∧
    observe [pay 9 1 2 40,first,second,extra,pay 10 4 1 60]=some ⟨0,0,40,60,60,10⟩ ∧
    observe [pay 9 1 2 80,first]=some ⟨0,20,80,0,20,20⟩ ∧
    observe [first,pay 11 1 2 80]=some ⟨0,40,60,0,40,20⟩ ∧
    observe [first,first]=none ∧ observe [second,first]=none ∧
    run partialFile {act with unlawful:=.unknown} .proportional window all=none := by
  repeat' first | apply And.intro | rfl

theorem methods :
    pass .proportional [] first=some (3,1,40,60) ∧
    pass .whole [] first=some (3,1,100,0) ∧
    pass .afterFull [] first=none ∧ pass .lastProvider [] first=none ∧
    pass .proportional [first] second=some (3,1,20,40) ∧
    pass .afterFull [first] second=some (3,1,100,0) ∧
    pass .lastProvider [first] second=some (3,1,100,0) ∧
    pass .afterFull [pay 9 1 2 40,first] second=none ∧
    pass .lastProvider [pay 9 1 2 40,first] second=some (3,1,60,0) ∧
    pass .proportional [first,second] extra=none ∧
    pass .proportional [pay 9 1 2 80] first=some (3,1,20,0) ∧
    pass .proportional [] (pay 9 1 2 40)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Title.Partial.Tests
