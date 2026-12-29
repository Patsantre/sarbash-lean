import Guarantees
import Witness
import Asymmetry
import Days
import Checks
set_option autoImplicit false

namespace Life.ZCases
open Model VChecks

def dates (d n : Day) := inp VAsymmetry.events 4 {p with breachD := some d, breachN := some n}
def deferred (day : Day) := inp [op,e 2 2 (.offsetApplied 2 35)] day
  {p with reimbursements := [rec 2 1]}


def several (call : Money) (later := false) (ask := 40) :=
  inp ([op,sec,e 3 1 (.paid 2 1 2 10),e 4 2 (.demand 2 ask),e 5 2 (.demandReceived 4),
    e 6 2 (.replyDeadline 4 3),e 7 3 (.paid 2 1 2 12),e 8 3 (.offsetApplied 2 8),
    e 9 3 (.remedies 4 0 0 false),e 10 4 (.demand 4 call)] ++
    if later then [e 11 4 (.paid 2 1 2 70)] else [])
    4 {p with link := some ⟨10,2,2,some 4⟩}

def direct := inp [op,e 2 1 (.security 2 50 false)] 1
def badSource (rs : List Recourse) := inp [op,sec,ag,e 4 4 (.paid 3 1 2 100),
   e 5 5 (.paid 2 3 2 15)] 5 {p with reimbursements := rs}
def unlinkedId := let v := partCall 20
  {v with rules := {v.rules with link := some ⟨8,2,2,some 4⟩}}
def clash := inp [op,sec,e 3 2 (.demand 2 100)] 2 {p with link := some ⟨3,2,2,none⟩}
def both (i : Input) := get i fun a => (a.oldEstimate.certain,a.newEstimate.certain)
def hearingBounds (i : Input) := get i fun a => (a.book.remaining,
  a.call.bind (fun c => c.assessment.bind Estimate.low),
  a.call.bind (fun c => c.assessment.bind Estimate.high),a.call.bind Hearing.within)

theorem lateAndMistyped :
    get (deferred 1) (fun a => a.book.remaining) = some 100 ∧
    fault (deferred 2) = some (2,"reimbursements.payment") ∧
    fault clash = some (3,"link.call") ∧ (evaluate unlinkedId).toOption = none ∧
    (evaluate (badSource [rec 5 5])).toOption = none ∧
    (evaluate (badSource [rec 5 4,rec 5 4])).toOption = none ∧
    get (badSource [rec 5 4]) (fun a => a.book.remaining) = some 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem splitCall :
    hearingBounds (partCall 20) = some (80,some 0,some 20,none) ∧
    get (partCall 20) (fun a => (a.oldEstimate.portion,a.oldEstimate.certain,
       fitsAmount 20 a.oldEstimate.low,fitsAmount 20 a.oldEstimate.high)) =
      some (some ⟨3,100,20,20,0,20⟩,none,some false,some true) := ⟨rfl,rfl⟩

theorem threeAnswers :
    get (several 30) (fun a => a.oldEstimate.portion) = some (some ⟨4,90,40,20,20,40⟩) ∧
    hearingBounds (several 20) = some (70,some 20,some 40,some true) ∧
    hearingBounds (several 30) = some (70,some 20,some 40,none) ∧
    hearingBounds (several 41) = some (70,some 20,some 40,some false) ∧
    hearingBounds (several 30 true) = some (0,some 20,some 40,none) ∧
    hearingBounds (several 30 false 91) = some (70,none,none,none) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem spentAndBlocked :
    get usedLimit (fun a => (a.newEstimate.exhausted,a.newEstimate.covered,
      a.newEstimate.certain,a.security.incoming.cover)) =
        some (true,some 0,some 0,.consentOpen) ∧
    get lostBar (fun a => (a.oldEstimate.blocked,a.oldEstimate.certain,
      a.security.original.breach)) = some (true,some 0,none) ∧
    get (Examples.sample 8) (fun a => (a.newEstimate.blocked,a.newEstimate.certain,
      a.security.incoming.cover)) = some (true,some 0,.consentOpen) ∧
    get direct (fun a => (a.oldEstimate.blocked,a.oldEstimate.certain)) = some (false,some 50) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem alternatingDates :
    both (dates 7 3) = some (some 0,some 50) ∧
    both (dates 3 7) = some (some 50,some 0) := ⟨rfl,rfl⟩

theorem noRefundBooking :
    get (inp over 2) (fun a => (a.book.remaining,a.book.excess,
      (a.review 2 .refund).toOption.map Ledger.Claim.due)) = some (0,15,some 15) ∧
    Examples.status back =
      some (.chronology (.atEvent 2 (e 3 3 (.paid 1 2 1 15)) (.wrongPerson .payer 1))) :=
  ⟨rfl,rfl⟩

def extra : List (String × String × Input) := [
  ("Z01","alternatingDates",dates 7 3),("Z02","alternatingDates",dates 3 7),
  ("Z03","noRefundBooking",inp over 2),("Z04","lateAndMistyped",deferred 1),
  ("Z05","lateAndMistyped",deferred 2),("Z06","threeAnswers",several 20),
  ("Z07","threeAnswers",several 30),("Z08","threeAnswers",several 41),
  ("Z09","threeAnswers",several 30 true),("Z10","spentAndBlocked",direct),
  ("Z11","lateAndMistyped",badSource [rec 5 5]),("Z12","lateAndMistyped",badSource [rec 5 4,rec 5 4]),
  ("Z13","lateAndMistyped",badSource [rec 5 4]),("Z14","lateAndMistyped",unlinkedId),
  ("Z15","threeAnswers",several 30 false 91),("Z16","lateAndMistyped",clash)]
end Life.ZCases
