import Dogma.CostAdvanceFile
import Dogma.CessionBankStageTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

namespace Dogma.Cession.Cost.Advance.Tests
open Bank.Price.Test (company file menu charge a b)
open Bank.Tests (booking remit)
open Mail.Trials (endDay)
open Cession.Trials (m)




def estimateMail : Quote := ⟨81,2,⟨6,2⟩,⟨m,1,7-2,true,true⟩⟩
def mailBill : Bill := ⟨82,81,m,2,1,⟨9,6⟩,9,2,true,false⟩
def mail : Line := ⟨81,⟨8,5⟩,⟨9,4⟩,true,some estimateMail,some mailBill⟩
def report (price : Nat) : Statement := ⟨booking,menu price,charge price⟩
def caseOf (xs : Journal) (price := 8) : File :=
  ⟨company,booking.booked,some (report price),mail,xs,false⟩
def base := caseOf []
def individual := {base with bank := file}
def old : Ask := ⟨.advance,2,[3],1,4,.solidary⟩
def buyer := {old with targets := [6]}
def together := {old with targets := [6,3]}
def later := {buyer with stage := .incurred,units := 2}
def still : Moment := ⟨8,4⟩
def due : Moment := ⟨6,3⟩
def cash (d : Item Delivery) (k : Key) : Row := ⟨d.uid,d.deal,d.time,⟨m,k,.receipt d.what⟩⟩
def advance := cash a 51
def completion := cash b 51
def letter (uid : Key) (time : Moment) (k : Key) (q : Ask) : Row :=
  ⟨uid,m.deal,time,⟨m,k,.request q⟩⟩
def first := letter 60 due 51 old
def second := letter 61 ⟨6,4⟩ 51 buyer
def courier := letter 62 still 81 together
def history := caseOf [first,second,advance,courier,completion]

def preview (x : File) (t : Moment) (w := Limit.instruction) (i := Slot.wire) :=
  (balance .proposal w x i t .advance).map Balance.openSum
def result (x : File) (i := Slot.wire) (t := endDay) (v := Reading.proposal) :=
  (balance v .spending x i t .incurred).map fun z => (z.base,z.offset,z.openSum,z.excess)

theorem timeline :
    preview base ⟨6,0⟩ = none ∧ preview base ⟨6,1⟩ = some 4 ∧
    preview base ⟨8,2⟩ = some 4 ∧ preview base remit.ordered = none ∧
    preview base remit.ordered .spending = some 4 ∧ preview base still = none ∧
    preview base still .spending = some 4 ∧ preview base ⟨9,1⟩ .spending = some 4 ∧
    result base .wire ⟨9,1⟩ = none ∧
    (position .proposal .instruction base .wire still).estimate.isSome = true ∧
    (position .proposal .instruction base .wire still).confirmed = none ∧
    preview base booking.booked .spending = none ∧
    result base .wire booking.booked = some (6,0,6,0) ∧
    preview {base with spent := remit.ordered} still .spending = none ∧
    result {base with spent := remit.ordered} .wire still = none ∧
    result {base with statement := none} = none ∧
    result {base with spent := ⟨9,3⟩} = none := by
  repeat' first | apply And.intro | rfl

theorem common :
    filed .proposal .instruction history .wire endDay first old = true ∧
    filed .proposal .instruction history .wire endDay second buyer = true ∧
    filed .proposal .instruction history .other endDay courier together = true ∧
    filed .proposal .instruction history .wire endDay courier together = false ∧
    filed .proposal .instruction base .wire endDay first old = false ∧
    preview history ⟨6,5⟩ = some 4 ∧ preview history ⟨7,1⟩ = some 0 ∧
    preview history still .spending = some 0 ∧
    preview history still .instruction .other = some 5 ∧
    result history .wire booking.booked = some (6,4,2,0) ∧
    result history .other booking.booked = none ∧
    result history .wire = some (6,6,0,0) ∧
    result history .other = some (7,0,7,0) ∧
    may .proposal .instruction history .wire booking.booked later = some true ∧
    may .proposal .instruction history .wire endDay later = some false ∧
    may .proposal .instruction history .other endDay later = some true := by
  repeat' first | apply And.intro | rfl

def query (q : Ask) := may .proposal .instruction base .wire due q
theorem addresses :
    query old = some true ∧ query buyer = some true ∧ query together = some true ∧
    query {buyer with units := 1} = some true ∧ query {buyer with units := 0} = some false ∧
    query {buyer with units := 5} = some false ∧ query {old with unit := 9} = some false ∧
    query {old with claimant := 3} = some false ∧ query {old with targets := []} = some false ∧
    query {old with targets := [3,3]} = some false ∧ query {old with targets := [9]} = some false ∧
    query {old with mode := .sole} = some false ∧ query {old with mode := .debtor} = some false ∧
    query {together with mode := .shares} = some false ∧ query later = some false := by
  repeat' first | apply And.intro | rfl

def receipt (p n : Nat) := cash {a with what := {a.what with giver := p,units := n}} 51
def remains (p n : Nat) (qs : List Person) (u : Nat) :=
  may .proposal .spending (caseOf [receipt p n]) .wire endDay
    {later with targets := qs,units := u}

theorem settlement :
    result (caseOf [advance] 5) = some (3,3,0,1) ∧
    result (caseOf [advance] 2) = some (0,0,0,4) ∧
    result (caseOf [advance] 6) = some (4,4,0,0) ∧
    result (caseOf [advance] 8) = some (6,4,2,0) ∧
    remains 3 4 [3] 2 = some true ∧ remains 3 4 [6] 2 = some true ∧
    remains 6 4 [6,3] 2 = some true ∧ remains 6 4 [3] 3 = some false ∧
    remains 3 6 [6] 1 = some false ∧ remains 6 6 [3] 1 = some false ∧
    result (caseOf [cash a 81]) .wire = some (6,0,6,0) ∧
    result (caseOf [cash a 81]) .other = some (7,4,3,0) := by
  repeat' first | apply And.intro | rfl

def vote (r : Move) (p : Person) (t : Moment) : File :=
  let x := company.placement
  {base with bank := {company with placement :=
    {x with facts := {x.facts with approvals := [⟨r,p,t,false⟩]}}}}
def wrong := {m with key := 8}
def tiny := (assign base false false false).file
def noCause := {base with bank := {company with proposal := {company.proposal with related := false}}}
def noExtra := {base with bank := {company with proposal := {company.proposal with tariff := menu 2}}}
def required := {individual with other := {mail with proof := some {mailBill with necessary := true}}}

theorem grounds :
    preview tiny due = none ∧ preview tiny due .instruction .other = none ∧
    result tiny .wire = some (6,0,6,0) ∧ result tiny .other = some (7,0,7,0) ∧
    preview noCause due = none ∧ preview noExtra due = none ∧
    preview (vote m 2 m.date) due = none ∧ result (vote m 2 m.date) .other = none ∧
    preview (vote wrong 2 m.date) due = some 4 ∧ preview (vote m 6 m.date) due = some 4 ∧
    preview (vote m 2 ⟨5,2⟩) due = some 4 ∧ preview {base with acceptedExpense := true} due = some 4 ∧
    may .paragraph .spending individual .wire due old = some false ∧
    may .paragraph .spending individual .other due old = some false ∧
    result base .wire endDay .paragraph = none ∧
    result individual .wire endDay .paragraph = some (6,0,6,0) ∧
    result individual .other endDay .paragraph = none ∧
    result required .other endDay .paragraph = some (7,0,7,0) ∧
    result individual .other endDay .proposal = some (7,0,7,0) ∧
    result {base with other := {mail with performance := false}} .other = none ∧
    result {base with other := {mail with proof := some {mailBill with caused := false}}} .other = none ∧
    (position .proposal .instruction {base with bank := {company with special := true}}
      .wire endDay).origin = .special ∧
    preview {base with bank := {company with special := true}} due = none := by
  repeat' first | apply And.intro | rfl

def alien := {advance with what := {advance.what with sale := wrong}}
def badLetter := {first with what := {first.what with sale := wrong}}
def mismatch (d : Delivery) := result (caseOf [cash {a with what := d} 51])
def wrongMail := {base with other :=
  {mail with
    quote := some {estimateMail with amount := {estimateMail.amount with move := wrong}},
    proof := some {mailBill with sale := wrong}}}

theorem wrongDebt :
    result (caseOf [alien]) = some (6,0,6,0) ∧
    mismatch {a.what with forKey := m.key} = some (6,0,6,0) ∧
    mismatch {a.what with recipient := 6} = some (6,0,6,0) ∧
    mismatch {a.what with object := .money 7} = some (6,0,6,0) ∧
    mismatch {a.what with giver := 9} = some (6,0,6,0) ∧
    filed .proposal .instruction (caseOf [badLetter]) .wire endDay badLetter old = false ∧
    preview wrongMail due .instruction .other = none ∧ result wrongMail .other = none ∧
    result {base with statement := some {report 8 with charge := {charge 8 with move := wrong}}} = none ∧
    result {base with statement := some {report 8 with posting := {booking with received := false}}} = none ∧
    result {base with statement := some {report 8 with tariff := menu 9}} = none ∧
    preview {base with bank := {company with order := {remit with reference := wrong}}} due = none ∧
    result {base with bank := {company with order := {remit with reference := wrong}}} = none := by
  repeat' first | apply And.intro | rfl

def another (k : Key) (t : Moment) := cash {a with uid := k,time := t} 81
def mixed (k : Key) (t : Moment) := caseOf [advance,another k t]
def askInGap : Question := ⟨.proposal,.wire,still,buyer⟩
def arrive : Question := ⟨.proposal,.wire,booking.booked,later⟩
def clear : Question := ⟨.proposal,.wire,due,old⟩
def postage : Question := ⟨.proposal,.other,due,old⟩

theorem order :
    audit (mixed 63 ⟨7,1⟩) endDay = false ∧ audit (mixed 63 ⟨7,2⟩) endDay = true ∧
    audit (mixed 53 ⟨7,2⟩) endDay = false ∧ audit (mixed 63 ⟨7,0⟩) endDay = false ∧
    audit (mixed 63 remit.ordered) endDay = false ∧
    audit (mixed 63 booking.booked) endDay = false ∧
    audit (mixed 63 mail.spent) endDay = false ∧
    audit (mixed 82 ⟨7,2⟩) endDay = false ∧
    audit {base with other := {mail with key := 51}} endDay = false ∧
    audit (mixed 63 ⟨7,1⟩) due = true ∧
    answer (variants (mixed 63 ⟨7,1⟩) .unknown .yes .yes) [askInGap] = none := by
  repeat' first | apply And.intro | rfl

def forked := [assign base true true false,assign base false false true]
def disputed := [World.mk .spending base,World.mk .spending {base with spent := remit.ordered}]

theorem forks :
    answer (variants base .unknown .yes .yes) [askInGap] = some .unknown ∧
    answer (variants base .no .yes .yes) [askInGap] = some .no ∧
    answer (variants base .yes .yes .yes) [askInGap] = some .yes ∧
    answer (variants base .unknown .unknown .yes) [clear] = some .unknown ∧
    answer (variants base .yes .conflict .yes) [clear] = some .conflict ∧
    answer (variants base .unknown .unknown .unknown) [arrive] = some .yes ∧
    answer disputed [askInGap] = some .unknown ∧
    answer forked [clear] = some .unknown ∧ answer forked [postage] = some .unknown ∧
    answer forked [clear,postage] = some .no := by
  repeat' first | apply And.intro | rfl

def during := letter 67 still 51 buyer
def inGap := caseOf [during]
def partly := caseOf [receipt 3 1,during]
def paidInGap := caseOf [during,cash {a with time := ⟨9,1⟩} 51]

theorem actualLetters :
    presented inGap .wire remit.ordered during buyer = false ∧
    presented inGap .wire endDay during buyer = true ∧
    filed .proposal .instruction inGap .wire endDay during buyer = false ∧
    filed .proposal .spending inGap .wire endDay during buyer = true ∧
    preview partly still .spending = some 3 ∧
    filed .proposal .spending partly .wire endDay during buyer = false ∧
    may .proposal .spending partly .wire still {buyer with units := 3} = some true ∧
    filed .proposal .spending paidInGap .wire endDay during buyer = true ∧
    preview paidInGap ⟨9,1⟩ .spending = some 0 ∧
    result paidInGap .wire booking.booked = some (6,4,2,0) ∧
    result (caseOf [cash a 81]) .other mail.spent = none ∧
    preview (caseOf [cash a 81]) mail.spent .spending .other = none ∧
    result (caseOf [cash a 81]) .other mailBill.seen = some (7,4,3,0) := by
  repeat' first | apply And.intro | rfl


theorem external :
    let low := {estimateMail with amount := {estimateMail.amount with estimate := 3}}
    let less := {base with other := {mail with quote := some low}}
    answer [.mk .instruction less,.mk .instruction base] [postage] = some .unknown ∧
    answer [.mk .instruction (vote m 2 m.date),.mk .instruction base] [clear] = some .unknown ∧
    answer [.mk .instruction required,.mk .instruction individual]
      [⟨.paragraph,.other,endDay,later⟩] = some .unknown := by
  repeat' first | apply And.intro | rfl




theorem counter :
    ¬ (∀ x, preview x still .spending = none) ∧
    ¬ (∀ x, result x .wire still ≠ none) ∧
    ¬ (∀ price, 2 ≤ price → price ≤ 6 →
      result (caseOf [advance] price) .wire endDay = some (4,4,0,0)) ∧
    ¬ (∀ x, result x .wire = some (6,4,2,0) → result x .other = some (7,4,3,0)) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have a : some 4 = (none : Option Nat) := h base
    cases a
  · exact h base rfl
  · have a : (some (3,3,0,1) : Option (Nat × Nat × Nat × Nat)) =
        some (4,4,0,0) := h 5 (by decide) (by decide)
    cases a
  · have a : (some (7,0,7,0) : Option (Nat × Nat × Nat × Nat)) =
        some (7,4,3,0) := h (caseOf [advance]) rfl
    cases a

end Dogma.Cession.Cost.Advance.Tests
