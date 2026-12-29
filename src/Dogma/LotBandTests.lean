import Dogma.LotBandResult
import Dogma.LotRenewalTests
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 25000
namespace Dogma.Amount.PieceOrder.Repeat.Bands.Trial
open Components MixedPayment
open Repeat.Tests (history initial finalPay pair term doc byReceipt)
def low : List Lot := [⟨.costs,200⟩,⟨.capital,500⟩,⟨.charge,300⟩]
def high : List Lot := [⟨.capital,500⟩,⟨.costs,200⟩,⟨.charge,300⟩]
def paper : Signed := ⟨doc.uid,doc.deal,doc.time,⟨term,true,208,low,high⟩⟩
def alone (n : Nat) := history [finalPay n]
def rising := pair 208 209
def falling := pair 209 208
def invoice (f : Data) (d := paper) (e := Evidence.yes) :=
  (Bands.read f d e).map Prod.snd
def a : Parts := ⟨200,0,8,0⟩
def b : Parts := ⟨0,0,209,0⟩
def balance : Parts := ⟨0,300,283,0⟩
def lower := {paper with what:={paper.what with ceiling:=207}}
def falseTerm := {term with precedes:=[(.body,.body)]}
def loop : Sheet := {byReceipt with what:={byReceipt.what with
  clause:={doc.what with lots:=high,term:=falseTerm}}}

theorem boundary :
    invoice (alone 208)=some (.post 82 a (.closed ⟨0,300,492,0⟩)) ∧
    invoice (alone 209)=some (.post 82 b (.closed ⟨200,300,291,0⟩)) ∧
    invoice rising=some (.post 81 a (.post 82 b (.closed balance))) ∧
    invoice falling=some (.post 81 b (.post 82 a (.closed balance))) ∧
    invoice rising lower=some (.post 81 ⟨0,0,208,0⟩ (.post 82 b (.closed ⟨200,300,83,0⟩))) ∧
    invoice (alone 417)=some (.post 82 ⟨0,0,417,0⟩ (.closed ⟨200,300,83,0⟩)) := by
  repeat' first | apply And.intro | rfl

theorem guards :
    invoice rising {paper with deal:=231}=none ∧
    invoice rising {paper with uid:=81}=none ∧
    invoice rising {paper with time:=⟨12,2⟩}=none ∧
    invoice rising {paper with what:={paper.what with terms:={term with signedBy:=19}}}=none ∧
    invoice (alone 208) {paper with what:={paper.what with large:=[]}}=none ∧
    invoice rising paper .unknown=none ∧ invoice rising paper .conflict=none ∧
    invoice rising paper .no=some (.post 81 ⟨200,8,0,0⟩
      (.post 82 ⟨0,209,0,0⟩ (.closed ⟨0,83,500,0⟩))) ∧
    invoice (history [{initial 208 with what:={(initial 208).what with forKey:=115}}])=none := by
  repeat' first | apply And.intro | rfl

theorem reflexive :
    agrees (alone 600) (main loop)=true ∧
    (interpret (alone 600) loop .yes).isSome=true ∧
    checked (alone 600) loop .yes=none ∧
    invoice rising {paper with what:={paper.what with terms:=falseTerm}}=none ∧
    invoice rising {paper with what:={paper.what with
      terms:={term with precedes:=[(.body,.costs),(.costs,.body)]}}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Amount.PieceOrder.Repeat.Bands.Trial
