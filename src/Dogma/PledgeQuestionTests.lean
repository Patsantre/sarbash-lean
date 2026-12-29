import Dogma.PledgeQuestionRights
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Personal.Transfer.Collateral.Question.Trials
open Trial (ten collateral)

def tenOnly : Case := {ten with payment:={ten.payment with secured:=ten.payment.primary.b}}
def lien := collateral 10
def paid (n : Nat) := public tenOnly lien n
def results (n : Nat) :=
  (paid n).map fun x =>
    (x.originalFirst.toOld,x.originalFirst.toNew,x.originalFirst.unused,
     x.equalRank.oldNumerator,x.equalRank.newNumerator,x.equalRank.denominator,x.equalRank.unused)

theorem samePledge :
    (titleOf tenOnly).map (fun z => (z.held,z.successor.units,z.successor.creditor,z.date))=
      some (5,5,2,⟨2,1⟩) ∧
    paid 6=[⟨⟨⟨5,5⟩,5,1,0⟩,⟨30,30,10,0⟩⟩] ∧
    (∀ x ∈ paid 6, x.equalRank.oldNumerator=3*x.equalRank.denominator ∧
      x.equalRank.newNumerator=3*x.equalRank.denominator ∧
      x.originalFirst.toOld=5 ∧ x.originalFirst.toNew=1) := by
  have eq : paid 6=[⟨⟨⟨5,5⟩,5,1,0⟩,⟨30,30,10,0⟩⟩] := rfl
  exact ⟨rfl,eq,by rw [eq];simp⟩

theorem edges :
    results 0=[(0,0,0,0,0,10,0)] ∧
    results 5=[(5,0,0,25,25,10,0)] ∧
    results 7=[(5,2,0,35,35,10,0)] ∧
    results 10=[(5,5,0,50,50,10,0)] ∧
    results 13=[(5,5,3,50,50,10,3)] ∧
    (∀ u : Nat, u*10≠35) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro u; omega

theorem controls :
    ten.payment.secured.units=100 ∧ ten.payment.primary.b.units=10 ∧
    public ten lien 6=[] ∧
    public {tenOnly with cut:=⟨2,0⟩} lien 6=[] ∧
    public tenOnly {lien with lien:={lien.lien with provider:=2}} 6=[] ∧
    public tenOnly {lien with lien:={lien.lien with provider:=0}} 6=[] ∧
    public tenOnly {lien with lien:={lien.lien with id:=8}} 6=[] ∧
    public tenOnly (collateral 9) 6=[] ∧
    public tenOnly (collateral 10 (some 4)) 6=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Collateral.Question.Trials
