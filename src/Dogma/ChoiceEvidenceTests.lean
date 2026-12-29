import Dogma.ChoiceEvidenceAudit
import Dogma.RefundDoubtTests
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option autoImplicit false
namespace Dogma.RefundDoubt.IndependentFacts
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)

namespace Probe
open Inbox.Bases.SecondLook.Trials (pay build demand packet askQ msg)
open Inbox.Bases.Separate.Trials (modifyOwn)



def parts (t : Repeat.Test) := askQ (unit:=.each) (ids:=[20,25]) (test:=t)
def file (ds : List Document) (told : Option Bool) : Request :=
  let x := build [pay 10 2 1 109,pay 20 4 1 39,pay 25 4 1 61] [] ds [] (some true)
    (some true) 100 told
  RefundDoubt.insert (modifyOwn none x) (askQ (test:=.unaware)) ⟨3,pay 15 1 2 9,.yes⟩

def secondDoc := [demand 61 25]
def knowledge (ds : List Document) (k : Option Bool) : Request :=
  let i := file ds (some false)
  {i with base:={i.base with awareness:=fun _ => some ⟨1,0,⟨some false,k⟩⟩}}

def byKnowledge (ds : List Document) (k : Option Bool) :=
  check .separate (knowledge ds k) (packet []) (parts .unaware) none 20

def byLetter (ds : List Document) (t : Dogma.Evidence) :=
  check .separate (file ds none) (packet [msg 11 12 t]) (parts .literal) none 20
def pair : Position := ⟨20,39,none,0,39,true,true⟩

theorem knowledgeElsewhere :
    calculate .separate (knowledge secondDoc none) (packet []) (parts .unaware) none 20 =
        some pair ∧
    byKnowledge [] none = none ∧ byKnowledge secondDoc none = none ∧
    byKnowledge [] (some true) = some ⟨20,39,none,0,39,true,false⟩ ∧
    byKnowledge secondDoc (some true) = none ∧
    byKnowledge secondDoc (some false) = some pair ∧
    (knowledge [] none).input.story = (knowledge secondDoc none).input.story ∧
    (knowledge [] none).base.awareness = (knowledge secondDoc none).base.awareness := by
  repeat' first | apply And.intro | rfl

theorem letterElsewhere :
    calculate .separate (file secondDoc none) (packet [msg 11 12 .unknown])
        (parts .literal) none 20 = some pair ∧
    byLetter [] .unknown = none ∧ byLetter secondDoc .unknown = none ∧
    byLetter secondDoc .yes = none ∧ byLetter secondDoc .no = some pair ∧
    (file [] none).base = (file secondDoc none).base := by
  repeat' first | apply And.intro | rfl

end Probe
end Dogma.RefundDoubt.IndependentFacts
