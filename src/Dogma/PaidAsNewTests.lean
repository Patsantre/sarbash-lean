import Dogma.PaidAsNewAnswer
import Dogma.InternalTests
import Dogma.AssumptionPleas
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

namespace Dogma.Assumption.Takeover.PaidAsNew.Tests
open Obligations.DebtAssumption (Clause PriceEvidence)
open Internal.Tests (neutral)

def payment (cl : Clause) (n := 100) : Internal.Record :=
  let a := Internal.Tests.a
  let t := {a with clause := cl, subject := {a.subject with units := n}}
  let x := Internal.Tests.x 41
  {x with text := t, signed := x.signed.map fun s => {s with text := t}}

def facts (x : Internal.Record) (k : Option Nat) (b := neutral) : Internal.Facts :=
  ⟨x.text,x.transfer,Internal.joined,k,b⟩

def old (x : Internal.Record) (k : Nat) :=
  Internal.result x .byPayment (facts x (some k)) .part
def ask (x : Internal.Record) (k : Option Nat) (v := Internal.Reading.part) (b := neutral) :=
  review x .byPayment (facts x k b) v
def get (x : Internal.Record) (k : Nat) :=
  title x .byPayment (facts x (some k)) .part

def joint := payment .ordinary
def sub := payment .subsidiary
def explicitJoint := payment .solidary


theorem prior :
    old joint 1 = some (.claim 40) ∧ old joint 0 = some (.claim 41) ∧
    old sub 1 = none ∧ old sub 0 = none ∧ old explicitJoint 1 = none ∧
    Internal.result joint .byPayment (facts joint none) .part = some .openAllocation ∧
    Internal.result joint .byPayment (facts joint (some 1)) .full = some .short ∧
    Internal.result joint .byPayment (facts (payment .ordinary 99) (some 1)) .part = none ∧
    rawTitle joint = some (token 41) ∧ rawTitle sub = some (token 41) ∧
    rawTitle explicitJoint = some (token 41) ∧
    ((book sub).inside ⟨3,2⟩ seen (fun _ => id)).toOption.bind (·.title) = none ∧
    (Compare.D.nBook 100 41).remaining = 59 ∧
    Internal.inquire joint .byPayment (facts joint (some 1)) .part 40 =
      some (.title (Internal.right .part 40) .missingTerm) ∧
    Internal.inquire joint .byPayment (facts joint (some 1)) .part 41 =
      some (.conditional (Internal.right .part 41) .otherTerms) ∧
    Internal.inquire sub .byPayment (facts sub (some 1)) .part 40 = none := by
  repeat' first | apply And.intro | rfl

theorem four :
    ask joint (some 1) = some (.solidary,59,.claim 40) ∧
    ask joint (some 0) = some (.solidary,59,.claim 41) ∧
    ask sub (some 1) = some (.subsidiary,59,.claim 40) ∧
    ask sub (some 0) = some (.subsidiary,59,.claim 41) ∧
    get joint 1 = some (.solidary,59,token 40) ∧ get joint 0 = some (.solidary,59,token 41) ∧
    get sub 1 = some (.subsidiary,59,token 40) ∧ get sub 0 = some (.subsidiary,59,token 41) ∧
    get explicitJoint 1 = some (.solidary,59,token 40) ∧
    get explicitJoint 0 = some (.solidary,59,token 41) := by
  repeat' first | apply And.intro | rfl



theorem threshold :
    ask sub (some 1) .full = some (.subsidiary,59,.short) ∧
    ask joint (some 1) .full = some (.solidary,59,.short) ∧
    ask (payment .subsidiary 41) (some 1) .full = some (.subsidiary,0,.claim 40) ∧
    ask (payment .subsidiary 41) (some 0) .full = some (.subsidiary,0,.claim 41) ∧
    ask (payment .ordinary 41) (some 1) .full = some (.solidary,0,.claim 40) ∧
    ask (payment .ordinary 41) (some 0) .full = some (.solidary,0,.claim 41) ∧
    rawTitle (payment .subsidiary 41) = some (token 41) := by
  repeat' first | apply And.intro | rfl

def pactFile (x : Internal.Record) : Internal.File :=
  let p := {Internal.Tests.paper with text := x.text}
  Internal.Tests.offered (Internal.Tests.votes p p)

theorem exceptions :
    ask sub (some 41) = some (.subsidiary,59,.own) ∧
    get sub 41 = none ∧ ask sub (some 42) = none ∧
    ask sub (some 40) = some (.subsidiary,59,.claim 1) ∧
    ask sub none = some (.subsidiary,59,.openAllocation) ∧
    ask sub (some 1) .part (pactFile sub) = some (.subsidiary,59,.excluded .yes .no) ∧
    ask sub (some 1) .part (pactFile joint) = some (.subsidiary,59,.claim 40) ∧
    ask sub (some 1) .part {neutral with nature := .yes} =
      some (.subsidiary,59,.excluded .no .yes) ∧
    ask sub (some 0) .part {neutral with complete := .unknown} =
      some (.subsidiary,59,.openException .unknown .no) ∧
    ask sub (some 1) .part {neutral with nature := .conflict} =
      some (.subsidiary,59,.conflict) ∧
    title sub .byPayment (facts sub (some 0) (pactFile sub)) .part = none := by
  repeat' first | apply And.intro | rfl



def wrongBearer := {sub with transfer := {sub.transfer with fact := .paid 3 1 3 41}}
def excess := payment .subsidiary 40
def badUnit : Defence.File :=
  {book sub with journal := [⟨7,3,cut,.external ⟨3,1,2,41,.principal⟩⟩]}

theorem challenge :
    book wrongBearer = book sub ∧ rawTitle wrongBearer = some (token 41) ∧
    ask wrongBearer (some 0) = none ∧
    rawTitle excess = some (token 40) ∧
    ((book excess).atTime cut seen).toOption.map
      (fun z => (z.1.account.remaining,z.1.excess)) = some (0,1) ∧
    get excess 1 = none ∧
    badUnit.inside cut seen (fun _ => id) = .error .wrongReceipt ∧
    balance {sub with signed := joint.signed} = none ∧
    balance (payment .release) = none ∧
    review sub .byPayment (facts joint (some 0)) .part = none ∧
    review sub .byPayment {facts sub (some 1) with payment := Compare.D.outlay 40} .part = none ∧
    review sub .byPayment {facts sub (some 1) with effective := ⟨3,4⟩} .part = none := by
  repeat' first | apply And.intro | rfl



def bill (q : Nat) : PriceEvidence Key Person Nat Nat :=
  let p := Defence.Tests.invoice q 7
  {p with
    currency := 1
    exchange := {p.exchange with customer := 2}
    terms := {p.terms with deadline := fun _ => .agreed (.fixed ⟨1,1,by decide⟩)}}

def price (q : Nat) :=
  ((book sub).priceClaims (bill q) cut seen true).toOption.map fun p =>
    (p.remaining,p.againstIncoming)

theorem priceCases :
    price 41 = some (59,none) ∧
    price 42 = some (59,some ⟨3,1,.perform 1⟩) ∧
    price 100 = some (59,some ⟨3,1,.perform 59⟩) := by
  repeat' first | apply And.intro | rfl



theorem noPriceRule :
    ¬ ∃ g : Defence.File → PriceEvidence Key Person Nat Nat → Nat,
      ∀ f y, review sub .byPayment f .part = some (.subsidiary,59,.claim y) →
        g (book sub) (bill 42) = y := by
  rintro ⟨g,h⟩
  have u := h (facts sub (some 1)) 40 four.2.2.1
  have w := h (facts sub (some 0)) 41 four.2.2.2.1
  exact absurd (u.symm.trans w) (by decide)

end Dogma.Assumption.Takeover.PaidAsNew.Tests
