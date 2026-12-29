import Dogma.GuaranteeTailDocument
import Dogma.GuaranteeDetermineTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000
namespace Dogma.Guarantee.Settlement.Tail.Tests
open Guarantee.Call Guarantee.Ledger
open Samples.Tests (separated)
def curve : Price := .fromDay 8 (.fixed 70)
  (.add (.fixed 80) (.subtract (.atMost 2 (.observed 7)) (.observed 7)))
def drop : Price := .add (.fixed 80) (.subtract (.fixed 2) (.observed 7))
def late : Price := .add (.fixed 80) (.subtract (.observed 7) (.fixed 1000))
def hidden : Price := .fromDay 15 curve (.add (.observed 1) (.observed 2))
def flatZero : Price := .subtract (.atMost 250 (.observed 7)) (.observed 7)
def page (q : Price) :=
  Intake.original ⟨⟨5,⟨1,2,3⟩,11,.money 1,q,⟨2,0⟩,14,10⟩,
    bankDoc.presentation,Sent.send .dispatched 2,.prohibited,none⟩
def evidence := Intake.proof [Sent.send .dispatched 2]
def due := {Call.amended with requested:=80}
def paid := Ledger.money 9 14 2 8 80
def recordAt (q : Price) (e := paid) (r := due) :=
  account (Trial.main q) r e Recourse.time silent (fun _ => false) [] 0

theorem breakThrough :
    resolve silent 8 curve=none ∧ Samples.answer silent 8 [7] 2 curve=.outside ∧
    Intake.inspect (page curve) evidence ⟨8,1⟩=.unresolved ∧
    document (page curve) evidence ⟨8,1⟩ [] 0=.nominal 80 ∧
    document (page curve) evidence ⟨7,1⟩ [] 0=.nominal 70 ∧
    document (page curve) evidence ⟨15,1⟩ [] 0=.outside ∧
    document (page drop) evidence ⟨8,1⟩ [] 0=.unresolved ∧
    document (page curve) (Intake.proof []) ⟨8,1⟩ [] 0=Intake.inspect (page curve) (Intake.proof []) ⟨8,1⟩ ∧
    document {(page curve) with quantity:=none} evidence ⟨8,1⟩ [] 0=.badDocument := by
  repeat' first | apply And.intro | rfl

theorem atPayment :
    Samples.account (Trial.main curve) due paid Recourse.time silent (fun _ => false) [7] 2=
      (some paid,.outside,.error .noCalculation) ∧
    recordAt curve=(some paid,.unique 80,.ok (0,0,80)) ∧
    recordAt drop=(some paid,.different,.error .noCalculation) ∧
    recordAt hidden=(some paid,.unique 80,.ok (0,0,80)) ∧
    recordAt curve paid {due with requested:=81}=(some paid,.unique 80,.error .rejected) ∧
    recordAt curve {paid with what:={paid.what with received:=false}}=
      (none,.unique 80,.error .notRecorded) ∧
    recordAt curve Trial.partialPay=(some Trial.partialPay,.unique 80,.ok (40,40,40)) := by
  repeat' first | apply And.intro | rfl

theorem distinguish :
    compute silent 8 drop [] 0=.different ∧
    trial silent 8 drop 0=82 ∧ trial silent 8 drop 2=80 ∧
    counter silent 8 late=some 1001 ∧ trial silent 8 late 1000=80 ∧
    trial silent 8 late 1001=81 ∧ compute silent 8 late [] 0=.different ∧
    compute silent 8 hidden [] 0=.unique 80 ∧ compute silent 15 hidden [] 0=.outside ∧
    compute silent 8 separated [7,8] 2=.different ∧
    compute (Samples.Tests.provided 8) 14 late [] 0=.unique 80 ∧
    compute silent 8 flatZero [] 0=.unique 0 := by
  repeat' first | apply And.intro | rfl

theorem noCut (keys : List Key) (m d : Nat) (from8 : 8≤d) :
    compute silent d curve keys m=.unique 80 ∧
    Samples.answer silent d keys m curve=.outside := by
  constructor
  · apply (computes ..).mpr
    have day := Nat.not_lt_of_ge from8
    refine ⟨.inr (.inl ⟨7,(domain ..).mp ?_⟩),?_⟩
    · simp [accepts,curve,day,silent]
    · intro u
      simp only [curve,amount,if_neg day,fill,silent]
      omega
  · simp [Samples.answer,Samples.covered,curve,Nat.not_lt_of_ge from8,silent]

end Dogma.Guarantee.Settlement.Tail.Tests
