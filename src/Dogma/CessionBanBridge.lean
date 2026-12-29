import Dogma.CessionBanTrials
set_option autoImplicit false
namespace Dogma.Cession.Ban.Archive
open Obligations.ClaimTransfer Cession.Archive Cession.Trials Ban.Trials
open Cession.Archive (clock proposal)
def proposed (known abuse consent judgment : Bool) : Proposal Key Person :=
  {proposal m (.agreement true true) with
    consent:=if consent then some ⟨m.id,m.debtor,m.next,clock m.date⟩ else none
    knewOrShouldKnow:=known
    jointIntentToHarm:=abuse
    annulledOnDebtorSuit:=judgment}

def run (r : Right) (known abuse consent judgment : Bool) :=
  (proposed known abuse consent judgment).atTime (Cession.Archive.claim r)
    {edition:=.book2016,contractualRestriction:=true} (clock today)

theorem protectedCash (known consent : Bool) :
    run cash known false consent false = .ok .passed ∧
      (assess .systematic .listed cash m today
        {ban ⟨known,false⟩ with release:=consent}).defeated = false := by
  cases known <;> cases consent <;> constructor <;> rfl

theorem inKind (known consent : Bool) :
    run goods known false consent false =
      .ok (if known && !consent then .challengeable .former382 else .passed) ∧
    (assess .systematic .listed goods m today
      {ban ⟨known,false⟩ with release:=consent}).ground = (known && !consent) := by
  cases known <;> cases consent <;> constructor <;> rfl

theorem decision :
    run goods true false false true = .ok (.annulled .former382) ∧
    run cash true false false true = .error .courtGround ∧
    run cash true true false true = .ok (.annulled .abuse) ∧
    run cash true true false false = .ok (.challengeable .abuse) ∧
    run cash false true true false = .ok .passed := by
  repeat' first | apply And.intro | rfl

def forcedResult (route : Route) :=
  ({proposal m route with knewOrShouldKnow:=true}).atTime (Cession.Archive.claim goods)
    {edition:=.book2016,contractualRestriction:=true} (clock today)

theorem saleWorks :
    forcedResult (.executionSale true) = .ok .passed ∧
    forcedResult (.insolvencySale true) = .ok .passed ∧
    forcedResult (.executionSale false) = .ok .noEvent ∧
    forcedResult (.agreement true true) = .ok (.challengeable .former382) := by
  repeat' first | apply And.intro | rfl



def withHarm (known harm judgment consent : Nat) : List Nat :=
  let breach := (consent == 0).toNat
  match run cash (known==1) (harm==1) (consent==1) (judgment==1) with
  | .ok .passed => [breach,1,6,100]
  | .ok (.challengeable .abuse) => [breach,5,6,100]
  | .ok (.annulled .abuse) => [breach,6,3,0]
  | .error .courtGround => [14,0,9,0,0,0]
  | _ => []

theorem separate :
    withHarm 1 1 1 0 = [1,6,3,0] ∧ withHarm 1 0 0 0 = [1,1,6,100] ∧
    withHarm 0 1 0 0 = [1,5,6,100] ∧ withHarm 0 1 1 1 = [14,0,9,0,0,0] ∧
    outcome .systematic .listed cash (event (deal true true)) today (ban ⟨true,false⟩ Ban.Trials.suit) true =
      some (splitAt cash m 100) := by decide
end Dogma.Cession.Ban.Archive
