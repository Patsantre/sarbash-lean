import Dogma.LossNoLimitNote
import Dogma.LossPetitionTrials
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5200000
namespace Dogma.Personal.End.General.Damages.Amount.Trials
open Damages.Tests (root pay t)
open Pleading.Trials (delayed)
def openTerms (x : Case) :=
  {x with terms:={x.terms with guaranty:={x.terms.guaranty with totalPaymentLimit:=none}}}
def ask (n : Nat) :=
  let p := Damages.Tests.petition 5
  {p with paper:={p.paper with hi:=n}}
def paid := {root with paid:=[pay 7]}
def allLoss := openTerms paid
def part := ask 10
def both := ask 37
def proofAt (x : Case) (pos : Nat) : Option Proof := some ⟨x.loss,t pos⟩
def see (x : Case) (ps := [part]) (n := 5) (v := Pleading.Rule.effective) (b := Source.noLimit) :=
  read x b (proofAt x n) v {} ps
def empty := {paid with security:={paid.security with surety:={paid.security.surety with cap:=0}}, terms:={paid.terms with guaranty:={paid.terms.guaranty with totalPaymentLimit:=some 0}}}

theorem original :
    Damages.resolve allLoss .filing {} [both]=none ∧
    see allLoss [both]=(true,.assessed 30 30) ∧
    see allLoss=(true,.assessed 3 30) ∧
    see allLoss [part,part]=see allLoss ∧
    see allLoss [part,both]=see allLoss [both] ∧
    see paid [part] 5 .effective .contractual=see allLoss ∧
    see paid=(true,.inconsistent) ∧
    see allLoss [part] 5 .effective .unclear=(true,.missingLimit) ∧
    see empty [part] 5 .effective .contractual=(true,.zeroRecorded) ∧
    read allLoss .noLimit none .proved {} [part]=(true,.missingProof) := by
  repeat' first | apply And.intro | rfl

def large := {allLoss with loss:={allLoss.loss with units:=50}}
theorem noFakeLimit :
    see large [ask 50]=(true,.assessed 43 43) ∧
    see {large with security:={large.security with surety:={large.security.surety with cap:=1}}}
      [ask 50]=see large [ask 50] ∧
    see {paid with loss:=large.loss} [ask 50] 5 .effective .contractual=
      (true,.assessed 40 40) ∧
    read large .noLimit (proofAt allLoss 5) .effective {} [ask 50]=(true,.invalidProof) ∧
    see {allLoss with paid:=[pay 7,pay 7]}=(true,.outside) ∧
    see allLoss [{part with paper:={part.paper with target:=9}}]=(false,.assessed 0 0) ∧
    see allLoss [{part with paper:={part.paper with warranty:=101}}]=(false,.assessed 0 0) ∧
    see allLoss [{part with paper:={part.paper with debt:=7}}]=(true,.assessed 0 0) := by
  repeat' first | apply And.intro | rfl

theorem timing :
    see allLoss [part] 5 .proved=(true,.assessed 3 30) ∧
    see allLoss [part] 6 .proved=(true,.assessed 0 0) ∧
    see allLoss [part] 6 .effective=(true,.assessed 3 30) ∧
    see allLoss [part] 2 .effective=(true,.invalidProof) ∧
    see allLoss [part] 10 .effective=(true,.invalidProof) ∧
    see (openTerms delayed) [part] 5 .effective=(true,.assessed 0 0) ∧
    see (openTerms delayed) [part] 5 .closing=(true,.assessed 10 37) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.End.General.Damages.Amount.Trials
