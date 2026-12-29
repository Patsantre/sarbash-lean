import Dogma.MixedShelterTests
set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Weather
theorem delivered (v r x n t ys e q z)
    (h : (e,q,z)∈claim v r x n t ys) :
    x.venue.category=.goods (.deliver x.intended) ∧
    x.venue.claim=x.file.breach.debt ∧ x.file.breach.debt.object=.thing x.item ∧
      x.venue.born.through x.shipment.time=true ∧
      x.actual ∉ Venue.answers .quote .all false x.venue := by
  have k := ((relief ..).mp h).1
  have s := differs x k
  obtain ⟨m,u,d,_,_,_,_,_,_,b,_⟩ := k
  exact ⟨d,m,b,u,s⟩

namespace Tests
open Fault.Trials (day)
def put (c : Venue.Category) := {x with venue:={venue with category:=c}}
def pair (d : Moment) :=
  {x with notice:=some {seen with learned:=d},plan:={roomPlan with capacity:=2,protects:=2,start:=⟨5,3⟩,finish:=⟨5,5⟩}}
theorem cargo :
    assess (put (.immovable 63 79)) 0=[] ∧ assess (put (.immovable 63 79)) 15=[] ∧
    assess (put (.goods (.deliver 8))) 15=[] ∧
    assess (put (.goods (.short true [] true))) 15=[] ∧
    assess (put (.goods (.carriage (some 7) []))) 15=[] ∧
    assess (put (.goods (.deliver 7))) 15=less ∧
    assess (pair ⟨5,3⟩) 10=[⟨10,10,0⟩] ∧ assess (pair ⟨5,3⟩) 11=[] ∧
    assess (pair ⟨5,4⟩) 10=[] ∧ assess (pair ⟨5,4⟩) 0=same := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Redress.Shared.Division.Weather
