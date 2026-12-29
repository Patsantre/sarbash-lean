import Dogma.EstateEvidenceTrials
import Dogma.EstatePaidFirst
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 26000
namespace Dogma.Personal.Transfer.Inheritance.File.Tests
open Inheritance.Trial Collateral.Trial

def tied (a b : Bool) := {base with nature:={base.nature with creditor:=⟨a,b⟩}}
def tiedByDebtor := {base with nature:={base.nature with debtor:=⟨true,false⟩}}

theorem profiles :
    history (book 50) (tied true false)=true ∧ amount (book 50) (tied true false)=40 ∧
    Mortal.enforce (original (book 50) (tied true false)) base.accepted (book 50).cut
      base.known true false false=some (inherited (book 50) base,.separate,40) ∧
    report (book 50) (tied true false) .analogy=none ∧
    report (book 50) (tied false true) .analogy=none ∧
    report (book 50) tiedByDebtor .analogy=none ∧
    report (book 50) (tied false false) .analogy=
      some ((4,2,true,false,50,0,50,0,10),[⟨0,40⟩]) ∧
    pool (book 50) (tied true false) ⟨4,0⟩=none := by
  repeat' first | apply And.intro | rfl

def priorHolder (who : Person) (n : Nat) :=
  let ps := if n=0 then [] else
    [{payment 12 n ⟨3,1⟩ with what:={first.what with giver:=who,units:=n}}]
  {afterPayment with accepted:={afterPayment.accepted with heir:=who},paid:=ps}

def share (n : Nat) (e : Data) :=
  (firstTransfer (book n) e).map fun a =>
    (a.1.creditor,a.1.debtor,a.1.units,a.2)

theorem earlierTransfer :
    lost (priorHolder 1 0)=none ∧
    share 50 (priorHolder 1 0)=some (2,0,50,0,50,40) ∧
    share 50 (priorHolder 1 25)=some (2,0,50,25,25,15) ∧
    share 50 (priorHolder 1 40)=some (2,0,50,40,10,0) ∧
    share 50 (priorHolder 1 41)=none ∧
    share 50 (priorHolder 2 0)=none ∧
    share 49 (priorHolder 1 0)=none ∧
    share 50 base=none ∧
    share 50 {(priorHolder 1 0) with nature:=(tied true false).nature}=none := by
  repeat' first | apply And.intro | rfl

def single (n : Nat) (v : Rank.FreeRule) :=
  let tiny := {matter 2 2 1 with cut:=⟨3,2⟩}
  let e := {base with accepted:={base.accepted with value:=1},paid:=if n=0 then [] else [payment 11 n ⟨3,1⟩]}
  (report tiny e v).map Prod.snd

theorem noHalf :
    single 0 .proportional=some [] ∧
    single 0 .analogy=some [⟨1,0⟩] ∧
    single 1 .analogy=some [] ∧
    single 1 .openChoice=some [⟨0,1⟩] ∧
    single 2 .openChoice=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Inheritance.File.Tests
