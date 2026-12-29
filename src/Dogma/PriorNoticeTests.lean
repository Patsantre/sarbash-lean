import Dogma.PriorNoticeDefence
import Dogma.TakeoverOrderTests



set_option autoImplicit false
set_option maxHeartbeats 14500000
set_option maxRecDepth 16000

namespace Dogma.PriorNotice.Tests
open Assumption.Takeover Secondary
open Secondary.Triangle hiding paid
open Assumption.Takeover.Tests (simple)
open Assumption.Takeover.Return.Tests (paid cause letters joined writ)
open Assumption.Takeover.Order.Tests (law rule)
open Notice.Tests (warn joinAt)
open Opposition.Tests (charge old)

def previous (a : Notice.File) (n := 45) (m := old) (v := Warning.Horizon.paid) :=
  Order.reply simple (law []) v paid a cause (charge paid n) m

def alone (i : Nat) := {letters with suit := none, letters := [warn i]}


theorem replay :
    Notice.Attendance.atCut paid.x letters ⟨8,1⟩ = some ⟨false,true,false⟩ ∧
    previous (alone 4) = some (.ordinary (some (.defence .no))) ∧
    previous (alone 5) = some (.ordinary none) ∧
    previous (alone 6) = some (.ordinary (some (.defence .yes))) ∧
    previous letters 44 = some (.ordinary (some (.defence .yes))) ∧
    previous letters 46 = some (.ordinary none) ∧
    previous letters 44 {old with opponent := 3} = some (.ordinary none) ∧
    previous letters 44 {old with heldThen := .unknown} =
      some (.ordinary (some (.defence .unknown))) ∧
    previous (joined 6) 44 = some (.ordinary (some (.defence .yes))) ∧
    previous (joined 6) 44 old .review = some (.ordinary (some (.defence .no))) := by
  repeat' first | apply And.intro | rfl

def source : Source := ⟨601,8,cause⟩
def filing (n : Nat) : Filing := ⟨601,charge paid n⟩
def right : EarlierRight := ⟨⟨6,5⟩,old⟩

def checkAt (a : Notice.File) (t : Moment) := before simple (law []) paid.x a t
def duties (w : Bool) (j : Option Bool) : Duties :=
  ⟨⟨⟨3,2,8⟩,⟨6,5⟩,w⟩,j.map (fun b => ⟨⟨3,2,51⟩,⟨8,0⟩,b⟩)⟩
def ask (n : Nat) (g := source) (p := paid) := assess simple (law []) p letters g (filing n)
def reply (a : Notice.File) (n := 44) (v := Warning.Horizon.paid) (m := right) :=
  defend simple (law []) v paid a source (filing n) m



theorem timeline :
    checkAt letters ⟨6,4⟩ = none ∧
    checkAt letters ⟨6,5⟩ = some (.ordinary (duties false none)) ∧
    checkAt letters ⟨8,0⟩ = some (.ordinary (duties false (some false))) ∧
    checkAt (joined 3) ⟨8,1⟩ = some (.ordinary (duties false (some false))) ∧
    checkAt (joined 3) ⟨9,3⟩ = some (.ordinary (duties false (some true))) ∧
    checkAt letters ⟨9,4⟩ = some (.ordinary (duties true (some false))) ∧
    checkAt (joined 3) ⟨9,4⟩ = some (.ordinary (duties true (some true))) ∧
    checkAt (alone 4) ⟨9,4⟩ = some (.ordinary (duties true none)) := by
  repeat' first | apply And.intro | rfl

theorem boundary :
    ledger paid 100 = some ⟨100,40,15,60,45,0,15⟩ ∧
    ask 0 = none ∧ ask 44 = some (.ordinary (.within 45)) ∧
    ask 45 = some (.ordinary (.within 45)) ∧ ask 46 = some (.ordinary (.excess 45 1)) ∧
    reply letters 44 = some (.ordinary (some (.defence .yes))) ∧
    reply letters 45 = some (.ordinary (some (.defence .yes))) ∧
    reply letters 46 = some (.ordinary none) := by
  repeat' first | apply And.intro | rfl



theorem changeOne :
    reply letters = some (.ordinary (some (.defence .yes))) ∧
    reply (joined 3) = some (.ordinary (some (.defence .no))) ∧
    assess simple (law []) paid (joined 3) source (filing 44) = ask 44 ∧
    reply {joined 3 with letters := []} = some (.ordinary (some (.defence .yes))) ∧
    reply (joined 6) = some (.ordinary (some (.defence .yes))) ∧
    reply (joined 6) 44 .review = some (.ordinary (some (.defence .no))) := by
  repeat' first | apply And.intro | rfl


theorem fromPending : reply letters = some (.ordinary (some (.defence .yes))) := by
  apply (atPayment (x := simple) (s := law []) (p := paid) (a := letters)
    (g := source) (q := filing 44) (m := right) (t := ⟨9,4⟩)
    (z := duties true (some false)) (n := 45) rfl rfl
    ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩ rfl rfl rfl).mpr
  exact Or.inr ⟨_,rfl,rfl⟩


def less := {paid with before := [Secondary.Triangle.Tests.paidMain 14]}
theorem oneUnit :
    ask 46 = some (.ordinary (.excess 45 1)) ∧
    ask 46 source less = some (.ordinary (.within 46)) ∧
    defend simple (law []) .paid less letters source (filing 46) right =
      some (.ordinary (some (.defence .yes))) := by
  repeat' first | apply And.intro | rfl

def badBill (b : Item Title) : Filing := ⟨601,⟨b,.yes⟩⟩
def original := (filing 44).request.bill
def attempt (q : Filing) := assess simple (law []) paid letters source q
def usingDoc (d : Return.Grounding) := ask 44 {source with doc := d}

theorem rejectSubstitution :
    attempt {filing 44 with cites := 602} = none ∧
    ask 44 {source with call := 3} = none ∧
    attempt (badBill {original with time := ⟨10,1⟩}) = none ∧
    attempt (badBill {original with what := {original.what with creditor := 1}}) = none ∧
    attempt (badBill {original with what := {original.what with debtor := 3}}) = none ∧
    attempt (badBill {original with what := {original.what with debt := 8}}) = none ∧
    attempt (badBill {original with what := {original.what with paid := 43}}) = none ∧
    attempt (badBill {original with what := {original.what with start := ⟨9,4⟩}}) = none ∧
    usingDoc {cause with assessed := ⟨9,4⟩} = none ∧
    usingDoc {cause with assessed := ⟨11,2⟩} = none ∧
    usingDoc {cause with against := 1} = none ∧
    usingDoc {cause with text := {cause.text with ref := {cause.text.ref with version := 5}}} = none ∧
    usingDoc {cause with right := .unknown} = some (.ordinary (.basis .unknown)) ∧
    usingDoc {cause with right := .conflict} = some (.ordinary (.basis .conflict)) ∧
    usingDoc {cause with right := .no} = some (.ordinary (.basis .no)) := by
  repeat' first | apply And.intro | rfl

def withRight (m : Opposition.Objection) := reply letters 44 .paid {right with fact := m}
theorem rejectActions :
    reply (alone 4) = some (.ordinary (some (.defence .no))) ∧
    reply (alone 5) = none ∧
    reply (alone 6) = some (.ordinary (some (.defence .yes))) ∧
    reply {letters with joins := [{joinAt 3 with what := ⟨3,2,8⟩}]} =
      some (.ordinary (some (.defence .yes))) ∧
    reply {letters with joins := [{joinAt 3 with what := ⟨3,1,51⟩}]} =
      some (.ordinary (some (.defence .yes))) ∧
    reply {letters with complete := .unknown} = some (.ordinary none) ∧
    reply letters 44 .paid {right with asOf := ⟨9,5⟩} = none ∧
    withRight {old with opponent := 3} = some (.ordinary none) ∧
    withRight {old with holder := 3} = some (.ordinary none) ∧
    withRight {old with previous := 3} = some (.ordinary none) ∧
    withRight {old with debt := 8} = some (.ordinary none) ∧
    withRight {old with heldThen := .no} = some (.ordinary (some (.defence .no))) ∧
    withRight {old with heldThen := .unknown} = some (.ordinary (some (.defence .unknown))) := by
  repeat' first | apply And.intro | rfl

def extra (t : Moment) := {simple with signed := ⟨simple.text,3,t⟩ :: simple.signed}
def altered (w : Means.Instant.Presentation.Wording) :=
  {paid.x with demand := {paid.x.demand with what := w}}
def inspect (c : Claim) := before simple (law []) c letters ⟨8,1⟩

theorem priorChecks :
    inspect (altered {paid.x.demand.what with against := 2}) = none ∧
    inspect (altered {paid.x.demand.what with sender := 2}) = none ∧
    inspect (altered {paid.x.demand.what with principalCall := 31}) = none ∧
    checkAt {letters with suit := some {writ with what := {paid.x.demand with uid := 9}}}
      ⟨8,1⟩ = none ∧
    checkAt {letters with joins := [{joinAt 3 with time := ⟨7,1⟩}]}
      ⟨9,4⟩ = some (.ordinary (duties true (some false))) ∧
    before (extra ⟨8,1⟩) (law []) paid.x letters ⟨8,1⟩ = none ∧
    before (extra ⟨8,2⟩) (law []) paid.x letters ⟨8,1⟩ = checkAt letters ⟨8,1⟩ ∧
    assess (extra ⟨11,1⟩) (law []) paid letters source (filing 44) = none ∧
    assess (extra ⟨11,2⟩) (law []) paid letters source (filing 44) = ask 44 ∧
    before simple (law [rule]) paid.x letters ⟨8,1⟩ = some (.special .second rule) ∧
    before simple (law [] .second .unknown) paid.x letters ⟨8,1⟩ = some (.unresolved .second) ∧
    assess simple (law [rule]) paid letters source (filing 44) = some (.special .second rule) ∧
    defend simple (law [rule]) .paid paid letters source (filing 44) right =
      some (.special .second rule) := by
  repeat' first | apply And.intro | rfl

def emptyFile : Notice.File := {letters with letters := []}
def uncertain := {paid.x with complete := Evidence.unknown}



theorem noMerits :
    grant simple uncertain = none ∧
    before simple (law []) uncertain emptyFile ⟨8,1⟩ =
      some (.ordinary (duties false (some false))) ∧
    checkAt emptyFile ⟨8,1⟩ = checkAt letters ⟨8,1⟩ ∧
    checkAt {emptyFile with complete := .unknown} ⟨8,1⟩ = none ∧
    reply {emptyFile with joins := [joinAt 3]} =
      some (.ordinary (some (.defence .yes))) := by
  repeat' first | apply And.intro | rfl

end Dogma.PriorNotice.Tests
