import Dogma.AssumptionMirror
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
namespace Dogma.Assumption.Defence.Mirror.Tests
open Obligations.DebtAssumption
open Assumption.Trials Defence.Tests

def counter : Counter := ⟨22,1,6,8,30,true,.ordinary⟩
def declineFile (dest : Nat) :=
  let f := file .release
  let q := f.agreement
  let notes := [Message.mk q.ref .declineRelease 6 dest ⟨3,0⟩ (.received ⟨4,1⟩) ⟨4,2⟩]
  {f with facts:={f.facts with messages:=notes}}
def after (f : Defence.File) (i := 2) (c := counter) (n := 30) :=
  review f ⟨4,i⟩ ⟨6,0⟩ c n
def former (f : Defence.File) (i := 2) :=
  f.setoff 6 counter 30 true ⟨4,i⟩ ⟨6,0⟩
def twoSides (m : Obligations.DebtAssumption.Mode) :=
  some (m,some (Offset.Bal.mk 70 0 0 30),some (Offset.Bal.mk 0 70 0 30))

theorem release :
    after (declineFile 1) 0=some (.replacement,none,none) ∧
    after (declineFile 1) 2=twoSides .solidary ∧
    after (declineFile 7) 2=some (.replacement,none,none) ∧
    after (file .ordinary)=twoSides .solidary ∧
    after (file .subsidiary)=none ∧
    after (file .ordinary) 2 {counter with item:=7}=some (.solidary,none,none) ∧
    after (file .ordinary) 2 {counter with id:=21}=some (.solidary,none,none) ∧
    after (file .ordinary) 2 counter 11=some (.solidary,some ⟨89,19,0,11⟩,some ⟨19,89,0,11⟩) ∧
    former (declineFile 1) 0=.ok ⟨.notADebtor,100,30⟩ ∧
    former (declineFile 1) 2=.ok ⟨.ownClaim,70,0⟩ ∧
    (declineFile 1).setoff 7 counter 30 true ⟨4,2⟩ ⟨6,0⟩=.ok ⟨.belongsToAnother,100,30⟩ := by
  repeat' first | apply And.intro | rfl

def bilateral (sign give : Bool) :=
  let facts := if give then late two 3 else gathered two 2
  let participants := if sign then facts.assents else facts.assents.filter fun x => x.signer != 6
  {file .release with agreement:=two,facts:={facts with assents:=participants}}

theorem refuse :
    after (bilateral true true)=some (.replacement,none,none) ∧
    after (bilateral false true)=twoSides .originalOnly ∧
    after (bilateral true false)=twoSides .originalOnly ∧
    after (bilateral false false)=twoSides .originalOnly ∧
    former (bilateral true true)=.ok ⟨.notADebtor,100,30⟩ ∧
    former (bilateral true false)=.ok ⟨.ownClaim,70,0⟩ ∧
    former (bilateral false true)=.ok ⟨.ownClaim,70,0⟩ ∧
    after (bilateral true false) 2 {counter with creditor:=7}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Defence.Mirror.Tests
