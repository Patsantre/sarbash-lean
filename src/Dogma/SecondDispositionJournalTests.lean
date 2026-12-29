import Dogma.SecondDispositionJournal
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
namespace Dogma.Cession.SecondDisposition.Tests
def reused : Records := {cash with secondPrice:=some [{paid 52 13 61 with uid:=1051}]}
def issuePrice (r : Records) := ((evaluate deniedBoth r).earlier.priceBack,
  (evaluate deniedBoth r).later.priceBack)

def visible (r : Records) (q := deniedBoth) :=
  let a := Journal.read q r
  (a.together,a.rows.earlier.priceBack,a.rows.later.priceBack)

theorem observed :
    issuePrice reused=(some 79,some 61) ∧
    visible cash=(true,some 79,some 61) ∧
    visible reused=(false,none,none) ∧
    (Journal.read deniedBoth reused).rows.earlier.claims=[direct a] ∧
    (Journal.read deniedBoth reused).rows.later.claims=[direct c] ∧
    visible {cash with secondPrice:=some [{paid 52 13 61 with uid:=51}]}=(false,none,none) := by
  repeat' first | apply And.intro | rfl

def tomorrow : Records :=
  {cash with payments:=some [{paid 52 13 61 with uid:=1051,time:=later}]}

theorem times :
    visible tomorrow=(true,some 79,some 61) ∧
    visible tomorrow (asOf deniedBoth later later)=(false,none,none) ∧
    visible cash (pair revoked)=(true,none,some 61) ∧
    visible cash challenge=(true,none,some 61) ∧
    owner (Journal.read (asOf challenge t3 t3) reused).rows.earlier=title 12 ∧
    (Journal.read (asOf challenge t3 t5) reused).rows.earlier.reportedPower = .conflict ∧
    visible cash (pair recovered)=(true,some 79,none) := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.SecondDisposition.Tests
