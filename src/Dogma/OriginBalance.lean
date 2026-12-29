import Dogma.OriginalReceiptTests



set_option autoImplicit false
namespace Dogma.Personal.OriginalReceipt.OriginBalance
open Transfer Transfer.SuretyOutcome Papers
open Listing (Status)
open Listing.Tests (first second all)
open Listing.Bundle.Tests (box packet)
open Tests




theorem shift {c a b v w f g es ys r s d}
    (h : read c a v f es = some r) (k : read c b w g ys = some s)
    (p : r.duty = some d) (q : s.duty = some d) (u : Nat) :
    (volume c.original a.actual.time a.previous + u =
     volume c.original b.actual.time b.previous ↔ r.title.held = s.title.held + u) ∧
    r.title.successor = s.title.successor := by
  obtain ⟨_,_,_,_,_,_,_,x,l⟩ := linked h p
  obtain ⟨_,_,_,_,_,_,_,y,m⟩ := linked k q
  exact ⟨by omega, l.trans m.symm⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def earlier (n : Nat) := {excess with previous := [beforePay n]}
def query (n : Nat) (ps : List Listing.Bundle.Packet) :=
  read limited (earlier n) .quotation all ps

theorem one :
    Listing.Bundle.read limited (earlier 1) .quotation all [] = none ∧
    query 1 [] = some ⟨{acquired with held := 59},⟨100,excess.actual,40⟩,1,some mandate,missing⟩ ∧
    (query 1 [box]).map (fun r => (r.payment.delivery,r.title.held,r.duty,r.papers)) =
      some (excess.actual,59,some mandate,Status.remaining []) ∧
    totals excess = some (41,40,40,60,1) ∧
    totals (earlier 1) = some (41,40,40,59,1) := by
  repeat' first | apply And.intro | rfl

def sheet (u : Nat) := {second with debt := {second.debt with units := u}}
def rest (u : Nat) :=
  (query 1 [packet 1 [first,sheet u]]).map Report.papers

theorem nominal :
    rest 100 = some (.remaining []) ∧
    rest 99 = some (.remaining [second]) ∧
    rest 59 = some (.remaining [second]) ∧
    rest 41 = some (.remaining [second]) ∧
    rest 40 = some (.remaining [second]) := by
  repeat' first | apply And.intro | rfl

theorem endOfAccount :
    totals (earlier 60) = some (41,40,40,0,1) ∧
    totals (earlier 61) = some (41,39,39,0,2) ∧
    (query 61 [box]).map (fun r => (r.duty,r.papers)) =
       some (some {mandate with amount := 39},Status.remaining []) ∧
    query 100 [] = none ∧ query 100 [box] = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.OriginalReceipt.OriginBalance
