import Dogma.DeedEvidentiaryLaw
import Dogma.TimelyPriceTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Cession.Bargains.Deed
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain
open PriceTime
set_option maxRecDepth 27000
set_option maxHeartbeats 5600000
namespace Cases

def four : Stamp := ⟨4,0⟩
def eight : Stamp := ⟨8,0⟩
def query (path := Path.book) (v := Separate.RuleAtSigning.each) : Query :=
  ⟨7,22,eight,Tests.seen,v,path⟩
def give (t := eight) : Mark := ⟨11,1,22,.convey 7,3,6,t⟩
def take (t := eight) : Mark := ⟨11,1,22,.convey 7,6,3,t⟩
def addTo (xs : List Mark) (kind : Closing Key := .underContract .onAvailability) :=
  let b := Tests.bargain Tests.sixth [Tests.a,Tests.last] kind
  {b with facts:={b.facts with declarations:=b.facts.declarations++xs}}
def entry (b : Sale) (q := query .book) (y := Function.confirms) :=
  (evaluate b q y).map fun z =>
    (z.signed,z.moved,z.deed,z.pos.holder,z.pos.original,z.pos.assigned)
def both := [give eight,take eight]
def doneAt (t d : Stamp) := some (four,t,d,some 6,0,100)

theorem evidenceOnly :
    extract (addTo both) eight Tests.seen .book =
      extract (addTo [give eight]) eight Tests.seen .book ∧
    entry (addTo both)=doneAt four eight ∧ entry (addTo [give eight])=none ∧
    entry (addTo both) (query .book) .condition=none ∧
    Separate.observed .each (addTo both) 7 eight=none ∧
    (extract (addTo [give eight]) eight Tests.seen .book).map
      (fun s => s.positions.map (·.assigned))=some [100] := by
  repeat' first | apply And.intro | rfl

theorem makesDifference :
    entry (addTo both (.separateAct 22)) (query .book) .condition=doneAt eight eight ∧
    entry (addTo both (.separateAct 22))=none ∧
    entry (addTo [give eight] (.separateAct 22)) (query .book) .condition=none ∧
    entry (addTo both .onFullPrice) (query (.price .onPayment))=doneAt Tests.seventh eight ∧
    entry (addTo both .onFullPrice) (query (.price .byDeadline))=none ∧
    entry (addTo both .onFullPrice) (query .book)=doneAt Tests.seventh eight := by
  repeat' first | apply And.intro | rfl

theorem doubleCheck :
    entry (addTo [give eight,{take eight with document:=21}])=none ∧
    entry (addTo [give eight,{take eight with version:=2}])=none ∧
    entry (addTo [give eight,{take eight with deal:=12}])=none ∧
    entry (addTo [give eight,{take eight with purpose:=.convey 8}])=none ∧
    entry (addTo [give eight,{take eight with byParty:=9}])=none ∧
    entry (addTo [give eight,{take eight with toParty:=9}])=none ∧
    entry (addTo [give eight,take ⟨8,1⟩])=none ∧
    entry (addTo both) {query .book with doc:=21}=none ∧
    entry (addTo both) {query .book with id:=8}=none := by
  repeat' first | apply And.intro | rfl

def early := [give ⟨3,9⟩,take eight]
theorem clocks :
    entry (addTo early)=none ∧ entry (addTo early) (query .book .last)=doneAt four eight ∧
    entry (addTo (early++[give four]))=doneAt four eight ∧
    entry (addTo [take eight,give Tests.sixth,take Tests.seventh,give four])=
      doneAt four Tests.seventh ∧
    entry (addTo [give ⟨3,9⟩,take ⟨3,9⟩]) (query .book .last)=none ∧
    entry (addTo [give four,take four])=doneAt four four := by
  repeat' first | apply And.intro | rfl

end Cases
end Dogma.Cession.Bargains.Deed
