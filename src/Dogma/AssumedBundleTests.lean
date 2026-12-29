import Dogma.AssumedBundle
set_option autoImplicit false
set_option maxHeartbeats 9100000
set_option maxRecDepth 24000
namespace Dogma.Assumption.ScopeOfRight.Series
open Obligations.DebtAssumption
open Defence (Time)
open Defence.Tests (file)
def moment (d : Nat) : Time := ⟨d,0⟩
def doc : Side := ⟨17,21,81,⟨6,1,.perform 81⟩,moment 3,none⟩
def p : Period :=
  { ref := (file .release).agreement.ref, id:=44,openingInterest:=5,fromExclusive:=1,
    through:=1,fixing:=0,regime:=.original true true,calendar:=fun _ => ⟨.common,none,none,none⟩,
    exercise:=(file .release).debt.exercise }
def shrink (k : Kind) (atDay:=2) (known:=3) (b:=ExceptionBasis.contract) : Rule :=
  ⟨k,b,moment atDay,moment known⟩
def fee (payer:=7) (recipient:=1) (units:=2) : Charge :=
  ⟨21,31,⟨3,1⟩,.interestPaid 44 payer recipient 8 units⟩
def principal : Charge := {fee with event:=.external ⟨7,1,8,2,.principal⟩}
def caseFile (rs : List Rule) (bs : List Charge:=[]) (cs : List Charge:=[]) : Packet :=
  ⟨{file .release with journal:=bs},⟨(file .release).agreement.ref,rs⟩,doc,p,none,
    moment 6,moment 8,cs⟩
def payment (n : Nat) : Option Duty := some ⟨7,1,.perform n⟩
def answer (x : Packet) :=
  let y:=read x
  (y.principal.toOption,y.act.toOption,y.accrued.toOption.map fun a =>
      (a.accrued,a.paid,a.againstIncoming))
def trial (rs : List Rule) (bs : List Charge:=[]) (cs : List Charge:=[]) :=
  answer (caseFile rs bs cs)
def whole := (some (payment 100),some (payment 81),some (5,0,payment 5))
def waiver := (some (payment 100),some (payment 81),some (5,0,(none : Option Duty)))
def waiting := (some (payment 100),some (payment 81),(none : Option (Nat × Nat × Option Duty)))
def reduced := (some (payment 100),some (payment 81),some (5,2,payment 3))

theorem modes (b : ExceptionBasis) :
    trial []=whole ∧ trial [shrink (.interest 44) 6 8 b]=waiver ∧
    trial [shrink (.interest 44) 7 8 b]=whole ∧
    trial [shrink (.interest 44) 6 9 b]=waiting ∧
    trial [shrink (.interest 44) 6 9 b,shrink (.interest 44) 5 7 b]=waiver ∧
    trial [shrink (.interest 43) 6 8 b]=whole ∧
    trial [shrink (.act 81) 6 8 b]=(some (payment 100),some none,some (5,0,payment 5)) ∧
    trial [shrink (.act 81) 6 9 b]=(some (payment 100),none,some (5,0,payment 5)) := by
  cases b <;> repeat' first | apply And.intro | rfl

def credited (x : Packet) :=
  (x.file.interestPosition x.rights x.period x.cut x.known (fun _ => id)).toOption.map
    fun i => (i.accrued,i.paid,i.againstIncoming)
theorem funds :
    trial [] [fee] [fee]=reduced ∧
    trial [] [fee] []=waiting ∧
    credited (caseFile [] [fee 9])=some (5,2,payment 3) ∧
    trial [] [fee 9] [fee]=waiting ∧
    trial [] [fee 9] [fee 9]=reduced ∧
    trial [] [fee 9 3] [fee 9 3]=waiting ∧
    trial [] [fee,fee] [fee]=reduced ∧
    trial [] [principal] []=(some (payment 98),some (payment 81),some (5,0,payment 5)) ∧
    trial [] [fee,principal] [fee]=(none,none,none) ∧
    answer {caseFile [] with document:={doc with performed:=some (moment 6)}}=
      (some (payment 100),some none,some (5,0,payment 5)) ∧
    answer {caseFile [] with document:={doc with duty:=⟨9,1,.perform 81⟩}}=
      (some (payment 100),none,some (5,0,payment 5)) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.ScopeOfRight.Series
