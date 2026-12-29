import Dogma.OptionalDemandResult
import Dogma.PaymentPurposeTests

set_option autoImplicit false

namespace Dogma.Optional.Demand.Tests
open Alternative Time

def before : Moment := ⟨12,2⟩
def after : Moment := ⟨12,3⟩
def proposed : Report := ⟨.yes,.yes,false,false,.no,false,.noTitleHere⟩
def finished : Report := ⟨.yes,.yes,true,true,.yes,false,.replacementDone⟩
def barred : Report := ⟨.no,.no,false,false,.no,false,.demand⟩
def lateFact : Report := ⟨.no,.no,true,true,.no,false,.lateAcceptance⟩
def tied : Report := ⟨.priority,.priority,true,true,.priority,false,.priorityOpen⟩
def unsuitable : Report := ⟨.yes,.no,true,false,.no,false,.noTitleHere⟩


def job (t : Moment) : Input := ⟨optional,clause,t,Purpose.tape (tenderAt 8 4 true)⟩

theorem original :
    terms.deadline = ⟨8,3⟩ ∧
    obliged optional clause before (tenderAt 8 4 true) = some false ∧
    complete optional clause after (tenderAt 8 4 true) = some false ∧
    decision .firstDemand optional clause after (job after).h = some .replacementDone ∧
    evaluate .firstDemand (job before) = some proposed ∧
    evaluate .firstDemand (job after) = some finished ∧
    evaluate .deadline (job before) = some barred ∧
    evaluate .deadline (job after) = some lateFact ∧
    Time.claim .deadline terms clause after (job after).h = true ∧
    barred.effect .acceptance = .remains ∧ lateFact.effect .acceptance = .noConclusion ∧
    finished.effect .acceptance = .ended ∧ finished.effect .qualitySurvives = .ended ∧
    finished.effect .quotation = .noConclusion := by
  repeat' first | apply And.intro | rfl



abbrev fee := Purpose.Tests.forty
def z : Pair := ⟨work,fee,10⟩
def x : Text := ⟨{bake with acts := [work,fee]},.hierarchy z,false⟩
def base := Purpose.tender (Purpose.Tests.record (some fee)) fee
def beginAt (pos : Nat) := {base with start := start 8 pos fee}
def pay := beginAt 4
def cutAt (b : Tender) (t : Moment := after) : Input := ⟨x,z,t,Purpose.tape b⟩
def check (b : Tender) := evaluate .firstDemand (cutAt b)
def replyStep := (Purpose.Tests.record (some fee)).answer
def notice (k : Nat) : Step := {ask 8 k with what := ⟨17,20,10,work,none⟩}
def lawsuit (k : Nat) := {notice k with uid := 9}
def events (d s : Option Step) (t := after) : Input :=
  ⟨x,z,t,{Purpose.tape (beginAt 5) with demand := d, suit := s}⟩

theorem witnessed (r : Rule) :
    Valid (cutAt pay) ∧ Valid (events (some (notice 4)) (some (lawsuit 5))) ∧
    evaluate r (cutAt (beginAt 2)) = some finished ∧
    evaluate r (cutAt (beginAt 3)) = some finished := by
  refine ⟨(ready_iff ..).mp rfl,(ready_iff ..).mp rfl,?_⟩
  cases r <;> exact ⟨rfl,rfl⟩

theorem five :
    evaluate .literal (cutAt pay before) = some {proposed with principal := .demand} ∧
    evaluate .observed (cutAt pay before) = some proposed ∧
    evaluate .litigation (cutAt pay before) = some proposed ∧
    evaluate .firstDemand (cutAt pay before) = some proposed ∧
    evaluate .deadline (cutAt pay before) = some barred ∧
    evaluate .literal (cutAt pay) = some finished ∧
    evaluate .observed (cutAt pay) = some finished ∧
    evaluate .litigation (cutAt pay) = some finished ∧
    evaluate .firstDemand (cutAt pay) = some finished ∧
    evaluate .deadline (cutAt pay) = some lateFact := by
  repeat' first | apply And.intro | rfl

theorem demandTimes :
    evaluate .firstDemand (events (some (notice 3)) none) = some finished ∧
    evaluate .firstDemand (events (some (notice 4)) none before) = some barred ∧
    evaluate .firstDemand (events (some (notice 4)) none) = some lateFact ∧
    evaluate .litigation (events (some (notice 4)) none) = some finished ∧
    evaluate .firstDemand (events (some (notice 5)) none) = some tied ∧
    evaluate .firstDemand (events (some (notice 5)) none before) =
      some {tied with linked := false,received := false,replaced := .no} ∧
    evaluate .firstDemand (events (some (notice 6)) none) = some finished ∧
    evaluate .firstDemand (events (some {notice 4 with deal := 18}) none) = some finished ∧
    evaluate .firstDemand (events (some (ask 8 4)) none) = some finished ∧
    evaluate .firstDemand (events (some {notice 4 with what := {(notice 4).what with actor := 10}}) none) =
      some finished ∧ tied.effect .acceptance = .noConclusion := by
  repeat' first | apply And.intro | rfl

theorem suitTimes :
    evaluate .firstDemand (events none (some (lawsuit 4))) = some lateFact ∧
    evaluate .litigation (events none (some (lawsuit 4))) = some lateFact ∧
    evaluate .litigation (events none (some (lawsuit 5))) = some tied ∧
    evaluate .litigation (events none (some (lawsuit 6))) = some finished ∧
    evaluate .firstDemand (events (some (notice 4)) (some (lawsuit 5))) = some lateFact ∧
    evaluate .litigation (events (some (notice 4)) (some (lawsuit 5))) = some tied ∧
    evaluate .firstDemand (events (some (notice 5)) (some (lawsuit 4))) = some lateFact ∧
    evaluate .observed (events (some (notice 4)) (some (lawsuit 4))) = some finished ∧
    evaluate .literal (events (some (notice 4)) (some (lawsuit 4))) = some finished := by
  repeat' first | apply And.intro | rfl

theorem amounts :
    check (units pay 39) = some unsuitable ∧ check (units pay 40) = some finished ∧
    check (units pay 41) = some unsuitable ∧
    check {pay with sound := false} = some unsuitable ∧
    check {pay with offer := {pay.offer with what := {pay.offer.what with object := .money 2}}} =
      some unsuitable ∧
    check {pay with offer := {pay.offer with what := {pay.offer.what with forKey := 18}}} =
      some unsuitable ∧
    check {pay with offer := {pay.offer with deal := 18}} = some unsuitable := by
  repeat' first | apply And.intro | rfl

theorem eachAmount (n : Nat) : due .firstDemand (cutAt (units pay n)) = .yes ↔ n = 40 := by
  have c : Corresponds (cutAt pay).a (cutAt pay).z (cutAt pay).t (units pay 40) :=
    (correct_iff ..).mp rfl
  have w : Window .firstDemand (cutAt pay) pay.start := by
    simp [Window,Blocks,cutAt,Purpose.tape,blank]
  change due .firstDemand {(cutAt pay) with h := {(cutAt pay).h with tender := some (units pay n)}} =
      .yes ↔ n = 40
  rw [quantity]
  exact ⟨fun h => h.1,fun h => ⟨h,c,w⟩⟩

def badStart (a : Address) := {pay with start := {pay.start with what := a}}
def badAnswer (a : Address) := {pay with acceptance := some {replyStep with what := a}}
def badOffer (v : Delivery) := {pay with offer := {pay.offer with what := v}}
def notBegun := {barred with linked := true}

theorem participants :
    check (badStart {pay.start.what with actor := 20}) = some notBegun ∧
    check (badStart {pay.start.what with actor := 30}) = some notBegun ∧
    check (badStart {pay.start.what with to := 10}) = some notBegun ∧
    check (badStart {pay.start.what with debt := 19}) = some notBegun ∧
    check (badStart {pay.start.what with act := sum}) = some notBegun ∧
    check (badOffer {pay.offer.what with giver := 20}) = some unsuitable ∧
    check (badOffer {pay.offer.what with recipient := 10}) = some unsuitable ∧
    check (badAnswer {replyStep.what with actor := 10}) = some proposed ∧
    check (badAnswer {replyStep.what with to := 20}) = some proposed ∧
    check (badAnswer {replyStep.what with act := sum}) = some proposed ∧
    check (badAnswer {replyStep.what with debt := 18}) = some proposed ∧
    check (badAnswer {replyStep.what with responseTo := some 1}) = some proposed ∧
    check {pay with acceptance := none} = some proposed := by
  repeat' first | apply And.intro | rfl

def earlyOffer := {base with offer := {pay.offer with time := ⟨8,3⟩}}
def paidInTime := {finished with inTime := true}

theorem moments :
    evaluate .firstDemand (cutAt pay ⟨8,3⟩) =
      some {barred with principal := .noTitleHere} ∧
    evaluate .firstDemand (cutAt pay ⟨8,4⟩) = some {proposed with mustAccept := .no} ∧
    evaluate .firstDemand (cutAt pay ⟨12,1⟩) = some {proposed with mustAccept := .no} ∧
    check {pay with start := start 0 9 fee} = some notBegun ∧
    check {pay with offer := {pay.offer with time := ⟨8,3⟩}} = some unsuitable ∧
    check {pay with offer := {pay.offer with time := ⟨12,4⟩}} =
      some {proposed with mustAccept := .no} ∧
    check {pay with acceptance := some {replyStep with time := ⟨12,1⟩}} = some proposed ∧
    check {pay with acceptance := some {replyStep with time := ⟨12,4⟩}} = some proposed ∧
    check {pay with acceptance := some {replyStep with time := ⟨12,2⟩}} = some finished ∧
    evaluate .deadline (cutAt earlyOffer) = some paidInTime ∧
    paidInTime.effect .quotation = .ended ∧
    evaluate .firstDemand (cutAt pay ⟨0,9⟩) = none := by
  repeat' first | apply And.intro | rfl

def empty : Input := ⟨x,z,⟨8,4⟩,blank⟩
def bare (s : Step) := {empty with h := {blank with reserve := some s}}
def beside (s : Step) := {empty with h := {blank with primary := some s}}
def initial := {proposed with mustAccept := .no}

theorem beforeTender :
    mayPropose .deadline empty pay.start = some .no ∧
    mayPropose .firstDemand empty pay.start = some .yes ∧
    mayPropose .firstDemand empty {pay.start with what := {pay.start.what with actor := 20}} =
      some .no ∧
    mayPropose .firstDemand empty (start 8 5 fee) = some .no ∧
    mayPropose .deadline empty base.start = some .yes ∧
    mayPropose .firstDemand (cutAt pay) base.start = none ∧
    mayPropose .firstDemand (cutAt pay) pay.start = some .yes ∧
    evaluate .deadline {empty with t := ⟨8,3⟩} = some {barred with principal := .noTitleHere} ∧
    evaluate .deadline empty = some barred ∧
    evaluate .deadline (bare pay.start) = some barred ∧
    evaluate .firstDemand (bare pay.start) = some initial ∧
    evaluate .firstDemand (beside pay.start) = some initial ∧
    evaluate .literal (bare base.start) = some {initial with principal := .demand} ∧
    evaluate .observed (bare base.start) = some initial ∧
    evaluate .literal (beside (start 8 3 work)) = some {barred with principal := .noTitleHere} ∧
    evaluate .literal (beside (start 8 4 work)) = some barred := by
  repeat' first | apply And.intro | rfl

def withOther (s : Step) : Input :=
  {cutAt pay with h := {(cutAt pay).h with primary := some s}}
def other := {base.start with uid := 8}
def collision := {events (some (notice 5)) none with
  h := {(events (some (notice 5)) none).h with primary := some {start 8 3 work with uid := 8}}}



theorem otherAction :
    commenced .deadline x.terms z after (withOther other).h = true ∧
    evaluate .deadline (withOther other) = some lateFact ∧
    evaluate .deadline {withOther other with t := before} =
      some {barred with principal := .noTitleHere} ∧
    evaluate .firstDemand collision = some {tied with principal := .lateAcceptance} ∧
    evaluate .firstDemand {collision with t := before} =
      some {tied with principal := .noTitleHere,replaced := .no,linked := false,received := false} ∧
    evaluate .firstDemand (withOther pay.start) = none ∧
    evaluate .firstDemand {cutAt pay with h := {(cutAt pay).h with reserve := some pay.start}} =
      some finished ∧
    evaluate .firstDemand {cutAt pay with h := {(cutAt pay).h with reserve := some base.start}} =
      none ∧
    evaluate .firstDemand (events (some {notice 4 with uid := 3}) none) = none ∧
    check {pay with acceptance := some {replyStep with uid := 1}} = none := by
  repeat' first | apply And.intro | rfl

theorem exclusions :
    evaluate .firstDemand {cutAt pay with z := ⟨fee,work,10⟩} = none ∧
    evaluate .firstDemand {cutAt pay with x := {x with evaluated := .doubt}} = none ∧
    evaluate .firstDemand {cutAt pay with x := {x with evaluated := .incomplete}} = none ∧
    evaluate .firstDemand {cutAt pay with x := {x with terms := {x.terms with k := 10}}} = none ∧
    evaluate .firstDemand {cutAt pay with x := Examples.silence,z := Examples.negative} = none ∧
    evaluate .firstDemand {cutAt pay with
      x := {x with evaluated := .hierarchy {z with authorized := 20}},
      z := {z with authorized := 20}} = none := by
  repeat' first | apply And.intro | rfl

namespace Money
open Purpose Purpose.Tests

def transaction (nominal : Act) (pos : Nat) : Input :=
  let m := record (some nominal)
  ⟨written,pair,after,tape {tender m nominal with start := start 8 pos nominal}⟩
def nominalReceipt (n : Nat) : Input :=
  let a := {replyStep with what := {replyStep.what with act := {sum with units := n}}}
  ⟨written,pair,after,tape {pay with acceptance := some a}⟩

theorem allocation :
    Purpose.Tests.assess (record none) = [.rest 60,.replaced] ∧
    Purpose.Tests.assess (record (some sum)) = [.rest 60] ∧
    Purpose.Tests.assess (record (some forty)) = [.replaced] ∧
    evaluate .deadline (transaction sum 3) = some {notBegun with principal := .noTitleHere} ∧
    evaluate .deadline (transaction forty 3) = some finished ∧
    evaluate .firstDemand (transaction forty 4) = some finished ∧
    evaluate .deadline (transaction forty 4) = some lateFact ∧
    evaluate .firstDemand (transaction sum 4) = some {notBegun with principal := .noTitleHere} ∧
    principalReceipt written.terms pair after (transaction forty 4).h = true ∧
    settled .firstDemand written.terms pair after (transaction forty 4).h = true := by
  repeat' first | apply And.intro | rfl

theorem amountsInAnswer :
    evaluate .firstDemand (nominalReceipt 39) = none ∧
    evaluate .firstDemand (nominalReceipt 40) = some finished ∧
    evaluate .firstDemand (nominalReceipt 41) = none ∧
    evaluate .firstDemand (nominalReceipt 100) = some proposed ∧
    decision .firstDemand written pair after (nominalReceipt 39).h = some .inconsistent ∧
    decision .firstDemand written pair after (nominalReceipt 41).h = some .inconsistent := by
  repeat' first | apply And.intro | rfl

end Money



theorem acceptanceAlone :
    Dogma.Accepted.State.ended ∈ Dogma.Accepted.Completion.read (.decision .acceptance)
      (receiptFile (cutAt pay) pay replyStep [⟨.term,5⟩] 5) after ∧
    evaluate .deadline (cutAt pay) = some lateFact ∧
    lateFact.received = true ∧ lateFact.canOffer = .no ∧ lateFact.mustAccept = .no ∧
    lateFact.replaced = .no ∧ lateFact.effect .acceptance = .noConclusion := by
  exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem refute :
    (¬ ∀ i y, evaluate .firstDemand i = some y → y.received = true → y.mustAccept = .yes) ∧
    (¬ ∀ i y, evaluate .firstDemand i = some y → y.mustAccept = .yes → y.received = true) ∧
    (¬ ∀ i y, evaluate .firstDemand i = some y → y.linked = true → y.received = true) ∧
    (¬ ∀ i y, evaluate .deadline i = some y → commenced .deadline i.a i.z i.t i.h = true →
      y.received = true → y.replaced = .yes) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have e := h (events (some (notice 4)) none) lateFact rfl rfl
    cases e
  · have e := h (cutAt pay before) proposed rfl rfl
    cases e
  · have e := h (cutAt (units pay 39)) unsuitable rfl rfl
    cases e
  · have e := h (withOther other) lateFact rfl rfl rfl
    cases e

end Dogma.Optional.Demand.Tests
