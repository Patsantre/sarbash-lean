import Dogma.InterestResidue
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 18000
namespace Dogma.Overdue.Period.Residue.Tests
def debt : Bond := ⟨32,30,31,.agreement,4,5,.doAct,.money 9,80⟩
def send (t : Moment) (n : Nat) (toWho := 5) : Item Delivery :=
  ⟨41,30,t,⟨32,4,toWho,.money 9,n⟩⟩
def papers : PublicationFile.Papers :=
  let loc : Forum := ⟨5,.individual 7⟩
  ⟨⟨loc,4,7,⟨4,1⟩,.yes⟩,⟨loc,[⟨7,true,.retailDeposit,9,5,7,5,365000⟩],none⟩⟩
def record (why : Cause) (e : GroundProof.Record) (xs : List (Item Delivery)) : Case :=
  ⟨⟨⟨debt,why,some 5,.yes,0,0,0⟩,xs,7,none⟩,
    ⟨debt,36,⟨6,8⟩,some 5,⟨35,30,⟨5,2⟩,e⟩,some ⟨4,7⟩⟩,⟨5,2⟩,7,⟨7,10⟩⟩
def priceOf (c : Case) (q := Stated.balance) :=
  quote q .quotation c (fun _ => .yes) papers 365 (fun _ => 365)
def hold (n : Nat) (t : Moment := ⟨4,6⟩) (who := 5) := record .retention (.held n .no) [send t 30 who]
def avoid (n : Nat) := record .evasion (.returnDue n .yes) [send ⟨4,6⟩ 30]
theorem nominal :
    remaining (hold 50)=50 ∧ (hold 50).book.reason.debt.units=80 ∧
    priceOf (hold 50) .original=none ∧ priceOf (hold 80) .original=some 15 ∧
    priceOf (avoid 50) .original=none ∧ priceOf (avoid 80) .original=some 15 ∧
    priceOf (hold 50)=some 15 ∧ priceOf (avoid 50)=some 15 ∧
    priceOf (hold 80)=none ∧ priceOf (avoid 80)=none ∧
    priceOf (hold 80) .available=some 15 ∧ priceOf (avoid 80) .available=none ∧
    priceOf (hold 49) .available=none ∧ priceOf (hold 51) .available=some 15 := by
  repeat' first | apply And.intro | rfl

theorem order :
    priceOf (hold 50 ⟨5,1⟩)=some 15 ∧ priceOf (hold 50 ⟨5,2⟩)=some 15 ∧
    priceOf (hold 50 ⟨5,3⟩)=none ∧ priceOf (hold 80 ⟨5,3⟩)=some 18 ∧
    priceOf (hold 80 ⟨5,2⟩ 6)=some 24 ∧ priceOf (hold 50 ⟨5,2⟩ 6)=none ∧
    priceOf (record .retention (.held 50 .unknown) [send ⟨5,1⟩ 30])=none ∧
    priceOf (record .retention (.held 50 .no) [send ⟨5,1⟩ 30,send ⟨5,1⟩ 30])=none ∧
    priceOf (record .evasion (.returnDue 0 .yes) [send ⟨5,1⟩ 80])=none ∧
    priceOf (record (.other 47) (.named 47 .yes) [send ⟨5,1⟩ 30])=some 15 := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Residue.Tests
