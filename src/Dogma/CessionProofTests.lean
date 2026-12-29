import Dogma.CessionProof
set_option autoImplicit false
namespace Dogma.Cession.Ban.Proof

theorem defeated_iff (v r m c t s xs z) (ok : consider v r m c t s xs=.reviewed z) :
    z.defeated=true ↔
      (∃ a, s=some a ∧ upheld m t a=true) ∧ (Foreign.cashBond r.b=false ∨ v=.isolated) ∧
      (Shown m (untilDecision m t s) xs .knew ∨
       v≠.actualOnly ∧ Shown m (untilDecision m t s) xs .should) := by
  obtain ⟨h,_,_,rfl⟩ := (review_iff ..).mp ok
  simp only [confirmed,Bool.and_eq_true,decide_eq_true_eq] at h
  have g : inspect r m t=.pass := h.1.1.2
  rw [defeat]
  change (_ ∧ _ ∧ _ ∧ _ ∧ ∃ a, s=some a ∧ upheld m t a=true) ↔ _
  simp only [g,true_and,show breach .listed (file m t s xs)=true from rfl]
  simp [file,basis,Shown,relevant,List.any_eq_true,and_assoc,and_comm,and_left_comm]

end Dogma.Cession.Ban.Proof
namespace Dogma.Cession.Ban.Proof.Tests
open Dogma.Cession.Trials
open Dogma.Cession.Ban.Trials (court today goods)

def c : Bargain := ⟨3,6,true,true,100⟩
def proof : Record := ⟨.should,m,6,⟨5,1⟩,⟨7,1⟩⟩
def known := {proof with what:=.knew}
def upheldCase := some (court true)
def pendingCase := some (court false)
def checkRecord (xs : List Record) := consider .systematic goods m c today upheldCase xs
def defeatHere := Result.reviewed ⟨true,true,true,true,none,false⟩
def stillOwes := Result.reviewed ⟨true,false,true,false,some false,true⟩

theorem beforeAfter :
    checkRecord [proof]=defeatHere ∧
    checkRecord [{proof with shown:=⟨7,2⟩}]=defeatHere ∧
    checkRecord [{proof with shown:=⟨7,3⟩}]=.incompatible ∧
    checkRecord [{proof with whenKnown:=⟨5,2⟩}]=.incompatible ∧
    checkRecord [{proof with shown:=⟨5,0⟩}]=.incompatible ∧
    checkRecord [{proof with subject:=3}]=.incompatible ∧
    checkRecord [{proof with transfer:={m with id:=12}}]=.incompatible ∧
    checkRecord [{proof with subject:=3},known]=defeatHere ∧
    checkRecord []=.incompatible := by decide

theorem litigation :
    consider .systematic goods m c today none []=.reviewed ⟨true,false,false,false,none,false⟩ ∧
    consider .systematic goods m c today none [known]=.reviewed ⟨true,true,false,false,none,false⟩ ∧
    consider .systematic goods m c today pendingCase [proof]=.reviewed ⟨true,true,true,false,none,false⟩ ∧
    consider .systematic goods m c today (some {(court true) with claimant:=3}) [proof]=
      .reviewed ⟨true,true,false,false,none,false⟩ ∧
    consider .actualOnly goods m c today upheldCase [proof]=.incompatible ∧
    consider .actualOnly goods m c today upheldCase [known]=defeatHere ∧
    consider .systematic goods m {c with willTake:=false} today upheldCase [known]=.incomplete ∧
    consider .systematic goods m {c with quantity:=101} today upheldCase [known]=.incomplete := by decide

theorem twoReadings :
    consider .systematic (claim 100) m c today pendingCase [known]=stillOwes ∧
    consider .systematic (claim 100) m c today pendingCase []=stillOwes ∧
    consider .systematic (claim 100) m c today upheldCase [known]=.incompatible ∧
    consider .isolated (claim 100) m c today upheldCase [known]=.reviewed ⟨true,true,true,true,some false,true⟩ ∧
    outcome .systematic .listed (claim 100) (caseFor m {c with quantity:=60}) today
      (file m today pendingCase [known]) true=some (splitAt (claim 100) m 60) ∧
    outcome .systematic .listed (claim 100) (caseFor m {c with quantity:=60}) today
      (file m today pendingCase [known]) false=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Ban.Proof.Tests
