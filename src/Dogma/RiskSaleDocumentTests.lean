import Dogma.RiskSaleDocument
import Dogma.RiskSaleTests
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 20000000
namespace Dogma.Indemnify.Sale.Document.Tests
open Indemnify.Trials (day remit window)
open Sale.Tests (suit transfer participation fees)
def deed : Instrument := ⟨12,31,participation,fees,.yes⟩
def early := {remit 2 109998 with time:=⟨9,1⟩}
def later := {remit 2 2 with time:=⟨9,2⟩,uid:=16}
def test (k : Survival.Status) (xs := [early]) (c := suit) (i := deed) :=
  run i window c none (some (Survival.judgment k)) ⟨false,true⟩ xs
def harm := {suit with base:={transfer with basis:=.injury}}
def other := {suit with base:={transfer with source:=13}}

theorem document :
    amount window harm none=some 110000 ∧ amount window other none=some 110000 ∧
    test .invalid [early] harm=none ∧ test .invalid [early] other=none ∧
    test .invalid [early] suit {deed with proven:=.unknown}=none ∧
    test .invalid [early] suit {deed with contract:=32}=none ∧
    test .invalid [early] {suit with terms:={fees with rate:=.fixed 110000}}=none ∧
    test .invalid [early] {suit with base:={transfer with key:=5}}=none ∧
    test .invalid [early] {suit with sale:={participation with issued:=11}}=none := by
  repeat' first | apply And.intro | rfl
theorem beforeRecognition :
    test .invalid=some (109998,[(.invalid,some ⟨110000,109998,2,0⟩)]) ∧
    test .unformed=some (109998,[(.unformed,some ⟨0,0,0,109998⟩)]) ∧
    test .invalid [early,later]=some (110000,[(.invalid,some ⟨110000,110000,0,0⟩)]) ∧
    test .invalid [later,early]=none ∧ test .invalid [early,early]=none ∧
    test .invalid [early,{later with time:=early.time}]=none ∧
    test .invalid [remit 3 109998]=none ∧
    test .invalid [{early with time:=day 6}]=none ∧
    test .invalid [{early with what:={early.what with giver:=4}}]=none ∧
    test .invalid [{early with what:={early.what with forKey:=4}}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Sale.Document.Tests
