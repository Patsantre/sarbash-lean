import Dogma.ConveyanceRegimeClaims
import Dogma.ExchangeCosts
import Dogma.ConveyanceCases

set_option autoImplicit false

namespace Dogma.Cession.Regime.Trials
open Dogma.Cession.Trials (m claim)
open Dogma.Cession.Exchange
open Dogma.Cession.Exchange.Trials (f payIn clear defect cs)

def sold := f (.sale 1 60 ⟨7,1⟩) 100
def given := f .gift 100
def sale := Papers.ofFile sold
def gift := Papers.ofFile given
def basic : Facts :=
  { voices := ⟨some 3,some 5⟩, cut := ⟨10,3⟩, seen := ⟨10,3⟩, review := clear,
    giftBan := false, voidBasis := false, approvals := {}, reading := .list }
def before := {basic with cut := ⟨7,0⟩}
def onDue := {basic with cut := ⟨7,1⟩}
def instalment := {basic with prices := [payIn 20]}
def paidUp := {basic with prices := [payIn 60]}
def broken := {instalment with review := defect}

def atTime (t : Moment) := {m with date := t}
def good (t : Moment) := Stage.assessed t (.acquired (splitAt (claim 100) (atTime t) 100))
def principal : Bond := ⟨7,17,21,.agreement,2,6,.doAct,.money 1,100⟩
def money (n : Nat) : Bond := ⟨24,23,11,.agreement,6,3,.doAct,.money 1,n⟩
def delivery : Demand := ⟨6,3,.doAct,.right 7,100⟩

def observe {α : Type} (p : Papers) (h : Facts) (q : Decision → α) : Option α :=
  match evaluate p h with
  | .error _ => none
  | .ok d => some (q d)

def claims (d : Decision) := (d.originalClaim,d.priceClaim,d.recourse)
def contents (d : Decision) := (promised d.agreement,term d.agreement,layers d)
def summary (d : Decision) := d.account.map fun z => (z.paid,z.left,z.matured)

theorem mutualRights :
    observe sale onDue contents = some (delivery,some ⟨money 60,⟨7,1⟩⟩,
      [.contract,.sale,.transfer382,.cession388]) ∧
    observe gift onDue contents = some (delivery,none,[.contract,.gift,.transfer382,.cession388]) ∧
    observe sale onDue Decision.progress = some (good m.date) ∧
    observe gift onDue Decision.progress = some (good m.date) ∧
    observe sale before claims = some (some principal,none,none) ∧
    observe sale onDue claims = some (some principal,some (money 60),none) ∧
    observe gift onDue claims = some (some principal,none,none) ∧
    observe sale instalment claims = some (some principal,some (money 40),none) ∧
    observe sale paidUp claims = some (some principal,none,none) := by
  repeat' first | apply And.intro | rfl

theorem conditions :
    evaluate {sale with offer := none} basic = .error .unpriced ∧
    evaluate (Papers.ofFile (f (.sale 1 0 ⟨7,1⟩) 100)) basic = .error .badLedger ∧
    evaluate {sale with assent := some .gift} basic = .error .noAgreement ∧
    evaluate {gift with consent := {gift.consent with willTake := false}} basic = .error .noAgreement ∧
    evaluate sale {basic with voices := ⟨some 3,none⟩} = .error .noAgreement ∧
    evaluate sale {basic with voices := ⟨some 3,some 4⟩} = .error .noAgreement ∧
    evaluate gift {basic with giftBan := true} = .error .giftBan ∧
    evaluate sale {basic with giftBan := true} = evaluate sale basic ∧
    evaluate sale {broken with voidBasis := true} = .error .voidBasis ∧
    evaluate gift instalment = .error .badLedger ∧
    evaluate sale {basic with prices := [{payIn 20 with deal := 17}]} = .error .badLedger ∧
    evaluate sale {basic with prices := [payIn 20,payIn 20]} = .error .badLedger ∧
    evaluate sale {basic with prices := [payIn 61]} = .error .badLedger ∧
    evaluate sale {basic with seen := ⟨10,2⟩} = .error .chronology := by
  repeat' first | apply And.intro | rfl

theorem invalidity :
    observe sale {broken with review := {defect with failure := .no}} claims =
      some (some principal,some (money 40),none) ∧
    observe sale instalment summary = observe sale broken summary ∧
    observe sale broken summary = some (some (20,40,40)) ∧
    observe sale broken claims = some (none,none,some (6,3,.due 20 0)) ∧
    observe sale {paidUp with review := defect} claims = some (none,none,some (6,3,.due 60 0)) ∧
    observe gift {basic with review := defect} claims = some (none,none,some (6,3,.due 0 0)) ∧
    observe sale {broken with reading := .together} claims = some (none,none,some (6,3,.outside)) ∧
    observe sale {broken with costs := [cs]} claims = some (none,none,some (6,3,.due 20 5)) ∧
    observe sale {broken with costs := [{cs with included := 3}]} claims =
      some (none,none,some (6,3,.due 20 2)) ∧
    observe sale {broken with costs := [cs,cs]} claims = some (none,none,some (6,3,.assess)) ∧
    observe sale {broken with review := {defect with contract := 99}} Decision.progress =
      some (.assessed m.date .pending) ∧
    observe sale {broken with review := {defect with failure := .conflict}} Decision.progress =
      some (.assessed m.date .conflict) := by
  repeat' first | apply And.intro | rfl

def shifted (u : Review) (t : Moment) : Review := {u with about := atTime t, known := t}
def laterDate : Moment := ⟨9,2⟩
def postponed := {instalment with pact := some (.notBefore laterDate), review := shifted clear laterDate}
def noConsent := {postponed with approvals := {essential := true}}
def withConsent (m' : Move) :=
  {noConsent with approvals := {essential := true, approvals := [⟨m',2,⟨9,1⟩,false⟩]}}

theorem delayed :
    observe sale {postponed with cut := ⟨9,1⟩} Decision.progress = some (.scheduled laterDate) ∧
    observe sale {postponed with cut := ⟨9,1⟩} summary = some (some (20,40,40)) ∧
    observe sale {postponed with cut := ⟨9,1⟩} claims = some (none,none,none) ∧
    observe sale {postponed with cut := ⟨9,2⟩} Decision.progress = some (good laterDate) ∧
    observe sale postponed claims = some (some principal,some (money 40),none) ∧
    observe sale {postponed with review := shifted defect laterDate} claims =
      some (none,none,some (6,3,.due 20 0)) ∧
    observe sale {postponed with review := defect} Decision.progress =
      some (.assessed laterDate .pending) ∧
    observe gift {basic with approvals := {ban := true}} Decision.progress =
      some (.checkConsent m.date) ∧
    observe sale {basic with approvals := {ban := true}} Decision.progress =
      some (.checkConsent m.date) ∧
    observe sale noConsent Decision.progress = some (.checkConsent laterDate) ∧
    observe sale (withConsent m) Decision.progress = some (.checkConsent laterDate) ∧
    observe sale (withConsent (atTime laterDate)) Decision.progress = some (good laterDate) := by
  repeat' first | apply And.intro | rfl

def early : Moment := ⟨2,1⟩
def doc := {sale with signing := atTime early}
def voices := {basic with voices := ⟨some 1,some 2⟩,review := shifted clear early}
def byAct (q : Option Nat) :=
  {voices with pact := some (.act ⟨some 3,q⟩ 1), review := clear}
def byPayment (n : Nat) :=
  {basic with
    pact := some .fullPrice, review := shifted clear ⟨9,1⟩,
    prices := [{payIn 20 with time := ⟨6,1⟩, uid := 70},payIn n]}
def special (d : Nat) (law : Option Moment) :=
  {basic with
    pact := some (.notBefore ⟨d,2⟩), law := law,
    review := shifted clear laterDate}

theorem clocks :
    observe sale {basic with pact := some .fullPrice} Decision.progress = some .waiting ∧
    observe sale {basic with pact := some (.act ⟨some 5,some 5⟩ 0)} Decision.progress =
      some .waiting ∧
    observe sale {basic with pact := some (.act ⟨some 5,some 5⟩ 1)} Decision.progress =
      some (good m.date) ∧
    observe doc voices Decision.progress = some (good early) ∧
    observe doc (byAct (some 5)) Decision.progress = some (good m.date) ∧
    observe doc (byAct none) Decision.progress = some .waiting ∧
    observe doc {voices with law := some ⟨4,1⟩,review := shifted clear ⟨4,1⟩}
      Decision.progress = some (good ⟨4,1⟩) ∧
    observe sale (byPayment 39) Decision.progress = some .waiting ∧
    observe sale (byPayment 40) Decision.progress = some (good ⟨9,1⟩) ∧
    observe sale (byPayment 39) summary = some (some (59,1,1)) ∧
    observe sale (byPayment 40) summary = some (some (60,0,0)) ∧
    observe sale (special 6 none) Decision.progress = some (.assessed ⟨6,2⟩ .pending) ∧
    observe sale (special 6 (some laterDate)) Decision.progress = some (good laterDate) ∧
    observe sale (special 12 none) Decision.progress = some (.scheduled ⟨12,2⟩) ∧
    observe sale (special 12 (some laterDate)) Decision.progress = some (good laterDate) := by
  repeat' first | apply And.intro | rfl


theorem overlap :
    legacy (evaluate sale instalment) =
      decideFile sold clear .list basic.cut basic.seen [payIn 20] [] ∧
    legacy (evaluate gift basic) =
      decideFile given clear .list basic.cut basic.seen [] [] ∧
    legacy (evaluate sale {broken with costs := [cs]}) =
      auditCosts sold defect .list basic.cut basic.seen [payIn 20] [⟨23,1,cs⟩] ∧
    legacy (evaluate sale postponed) = none ∧
    legacy (evaluate gift {basic with giftBan := true}) = none ∧
    (decideFile given clear .list basic.cut basic.seen [] []).map Report.title =
      some (.acquired (splitAt (claim 100) m 100)) := by
  repeat' first | apply And.intro | rfl




theorem counterexample :
    decideFile (moved sold laterDate) postponed.review .list basic.cut basic.seen [payIn 20] [] =
      none ∧
    observe sale postponed summary = some (some (20,40,40)) ∧
    observe sale {postponed with review := {defect with known := basic.cut}} claims =
      some (none,none,none) ∧
    observe sale {postponed with review := {defect with known := basic.cut, about := atTime laterDate}} claims = some (none,none,some (6,3,.due 20 0)) ∧
    observe sale {broken with seen := ⟨10,3⟩,review := {defect with known := ⟨10,4⟩}}
      Decision.progress = some (.assessed m.date .pending) ∧
    observe sale {broken with seen := ⟨10,4⟩,review := {defect with known := ⟨10,4⟩}}
      Decision.progress = some (.assessed m.date (.invalid (.due 20 0))) := by
  repeat' first | apply And.intro | rfl

def explicitTime := {basic with pact := some .immediate}

theorem explanation :
    observe sale basic Decision.timing = some .silence ∧
    observe sale explicitTime Decision.timing = some .express ∧
    observe sale explicitTime Decision.progress = observe sale basic Decision.progress ∧
    motives sold basic m.date .unknown = .unknown ∧
    motives sold basic m.date .no = .no ∧ motives sold basic m.date .yes = .yes ∧
    ¬ Arrived m.date m.date 3 ∧ Arrived m.date ⟨8,1⟩ 3 ∧
    date sold basic = some m.date := by
  unfold Arrived
  repeat' first | apply And.intro | rfl | decide

section Book
open Obligations.ClaimTransfer.Bargain




def book (isGift wait : Bool) (h : Facts) :=
  let mode : Closing Key := if wait then .onFullPrice else .underContract .onAvailability
  let b := Bargains.Trials.exampleBook mode 0
  let right := Prospect.Archive.asset 7 3 100 1
  let desc := Prospect.Archive.description 7
  {b with
    contract := {b.contract with
      id := 23, description := {desc with contract := some 17},
      basis := if isGift then .gift else .sale (.money 1) (.fixed 60),
      considerationDue := if isGift then none else some ⟨7,1⟩}
    rights := [{right with contract := 17}]
    facts := {b.facts with
      declarations := [⟨23,1,21,.contract,3,6,⟨3,1⟩⟩,⟨23,1,21,.contract,6,3,⟨5,1⟩⟩]
      payments := h.prices.map fun (e : Item Delivery) =>
        ⟨e.deal,e.uid,Archive.clock e.time,⟨1,e.what.giver,e.what.recipient,e.what.object,e.what.units,false⟩⟩}}

def previous (isGift wait : Bool) (h : Facts) : Option (Nat × Nat × Nat) := do
  let .ok sheet := (book isGift wait h).atTime (Archive.clock h.cut) (Archive.clock h.seen) | none
  let price ← sheet.consideration
  let [r] := sheet.positions | none
  return (r.original,r.assigned,← price.balance)

def distribution (p : Papers) (h : Facts) : Option (Nat × Nat × Nat) := do
  let .ok d := evaluate p h | none
  let left := (d.account.map Price.left).getD 0
  match d.progress with
  | .assessed _ (.acquired s) => some (s.prior.b.units,s.acquired.b.units,left)
  | .waiting | .scheduled _ => some (p.right.b.units,0,left)
  | _ => none

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem bookAgreement :
    previous false false instalment = distribution sale instalment ∧
    previous true false basic = distribution gift basic ∧
    previous false true (byPayment 39) = distribution sale (byPayment 39) ∧
    previous false true (byPayment 40) = distribution sale (byPayment 40) ∧
    distribution sale instalment = some (0,100,40) ∧
    distribution gift basic = some (0,100,0) ∧
    distribution sale (byPayment 39) = some (100,0,1) ∧
    distribution sale (byPayment 40) = some (0,100,0) := by
  repeat' first | apply And.intro | rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem priceBeforePassage :
    (book false true (byPayment 39)).priceDuty
        (Archive.clock basic.cut) (Archive.clock basic.seen) (fun o n => (o,n)) true =
      .ok (some ⟨6,3,.perform (.money 1,1)⟩) ∧
    observe sale (byPayment 39) Decision.dueByTerms = some (some (money 1)) ∧
    observe sale (byPayment 39) claims = some (none,none,none) ∧
    observe sale (byPayment 40) Decision.dueByTerms = some none ∧
    observe sale (byPayment 40) claims = some (some principal,none,none) ∧
    observe sale broken Decision.dueByTerms = some (some (money 40)) ∧
    observe sale broken Decision.priceClaim = some none := by
  repeat' first | apply And.intro | rfl

end Book



theorem witness :
    (Proper sold instalment ∧
      Mutual sold delivery (some ⟨money 60,⟨7,1⟩⟩) ∧
      Accounted sold instalment (some ⟨⟨money 60,⟨7,1⟩⟩,20,40,40⟩) ∧
      Acquired sold instalment m.date (splitAt (claim 100) m 100)) ∧
    (Proper sold broken ∧ Reached sold broken m.date ∧ Verified sold broken m.date .yes ∧
      Contribution sold broken 20 ∧ Additional sold broken 20 0) := by
  have one := (history_iff sale instalment sold delivery (some ⟨money 60,⟨7,1⟩⟩)
      (some ⟨⟨money 60,⟨7,1⟩⟩,20,40,40⟩) m.date (splitAt (claim 100) m 100)).mp
    ⟨⟨sold,.silence,bill sold basic.cut [payIn 20],good m.date⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let d := Decision.mk sold .silence (bill sold basic.cut [payIn 20])
    (.assessed m.date (.invalid (.due 20 0)))
  have ok : evaluate sale broken = .ok d := rfl
  have reached := (invalid_iff ok m.date (.due 20 0)).mp rfl
  have two := (recourse_iff ok 6 3 20 0).mp rfl
  obtain ⟨t,stamp,_,_,contrib,extra⟩ := two.2.2
  have proper := ((evaluate_iff ..).mp ok).2.1
  have eq : t = m.date := Option.some.inj (((date_iff proper _).mpr stamp.1).symm.trans
    ((date_iff proper _).mpr reached.1.1))
  subst t
  exact ⟨one.2,proper,reached.1,reached.2.1,contrib,extra⟩

end Dogma.Cession.Regime.Trials
