import Dogma.MovedReceiptsLedger
import Dogma.MovedAccrualTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000
namespace Dogma.Cession.MovedAccrual.Funds

theorem borrowerFirst (p : Person) (z : Panel) (d g : Item Delivery)
    (a : d.what.giver ≠ p) (b : g.what.giver = p) :
    let first := post p ⟨z.account.thenBase.total,z.cover.units⟩ d
    let second := post p first.remaining g
    (first.used,second.used,second.remaining.due) = satisfy z d.what.units g.what.units := by
  simp [post,satisfy,a,b]
  omega

theorem sameCalculation {x h r} (ok : atFiling x h = some r) (d g : Item Delivery)
    (a : d.what.giver ≠ x.guarantor) (b : g.what.giver = x.guarantor) :
    let first := post x.guarantor (start r) d
    let second := post x.guarantor first.remaining g
    (first.used,second.used,second.remaining.due) =
      satisfy r.period d.what.units g.what.units := by
  have eq := ((filing_iff ..).mp ok).2
  unfold start
  rw [←eq]
  exact borrowerFirst _ _ _ _ a b

namespace Examples
open Dogma.Cession.MovedAccrual.Tests (clear own)

def wire (i pos who key n : Nat) : Item Delivery :=
  ⟨i,17,⟨24,pos⟩,⟨key,who,6,.money 1,n⟩⟩
def d (p : Nat) (n := 70) := wire 81 p 2 7 n
def g (p : Nat) (n := 50) := wire 82 p 9 12 n
def data (es : List (Item Delivery)) :=
  (read own clear es).map fun r =>
    (r.1.period.account.now.total,r.2.1.map fun l => (l.bySurety,l.used,l.excess),r.2.2)

theorem casesAtFiling :
    data [] = some (90,[],⟨90,50⟩) ∧
    data [d 2,g 3] = some (90,[(false,70,0),(true,20,30)],⟨0,0⟩) ∧
    data [g 2,d 3] = some (90,[(true,50,0),(false,40,30)],⟨0,0⟩) ∧
    data [d 2 90] = some (90,[(false,90,0)],⟨0,0⟩) ∧
    data [d 2 90,g 3] = some (90,[(false,90,0),(true,0,50)],⟨0,0⟩) ∧
    data [g 2 35,wire 83 3 9 12 35] = some (90,[(true,35,0),(true,15,20)],⟨40,0⟩) := by
  repeat' first | apply And.intro | rfl

theorem attacks :
    data [d 2,g 2] = none ∧ data [d 3,g 2] = none ∧ data [d 1] = none ∧
    data [d 2,{g 3 with uid := 81}] = none ∧ data [wire 62 2 2 7 70] = none ∧
    data [wire 83 2 9 7 50] = none ∧ data [wire 83 2 2 12 50] = none ∧
    data [wire 83 2 9 13 50] = none ∧
    data [wire 83 2 3 12 50] = none ∧
    data [d 2,{g 3 with time := ⟨25,2⟩}] = data [d 2] := by
  repeat' first | apply And.intro | rfl
end Examples
end Dogma.Cession.MovedAccrual.Funds
