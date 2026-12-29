import Dogma.PaperScope
import Dogma.PartRefusalTests

set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Portion.Examples
open Trial

def painting (separable : Bool) : Receipt.Scene :=
  let x := Instalments.piece 50
  ⟨icon.debt,x,true,⟨5,9⟩,some ⟨7,x.uid,10,20,x.time⟩,none,false,
    {partialTerms with separable:=separable,provisions:=[]}⟩

theorem admissible :
    (painting false).accepted=true ∧
    Receipt.due (painting false) Receipt.Trials.a=none ∧
    (Receipt.after (painting false)).openAmount=100 ∧
    Receipt.due (painting true) Receipt.Trials.a=some ⟨true,false,false⟩ ∧
    (Receipt.after (painting true)).openAmount=50 ∧
    Receipt.due {painting true with policy:={partialTerms with together:=true}} Receipt.Trials.a=none := by
  repeat' first | apply And.intro | rfl

def req : Request := ⟨some Trial.demand,none,false,some refusalOfPaper,none⟩
def endAt : Moment := ⟨10,0⟩
def stopAt (a : Tender) (q := req) := blocked a q Receipt.Trials.a .general endAt
def original := (paid 60).debt
def span : Delay.Span := ⟨original,⟨60,100⟩,⟨9,5⟩,endAt,true,true⟩
def run (a : Tender) (when_ : Moment) (n : Nat) (q := req) :=
  let c : Delay.Calendar :=
    ⟨original,⟨5,2⟩,[(⟨0,60⟩,⟨4,2⟩)],(spanTo a q Receipt.Trials.a .general endAt).toList⟩
  (Delay.openAt c n when_,Delay.creditor c n when_,Delay.lateDebt c n when_)

theorem calendar :
    stopAt (paid 60)=some span ∧
    run (paid 60) ⟨9,6⟩ 59=(false,false,false) ∧
    run (paid 60) ⟨9,6⟩ 60=(true,true,false) ∧
    run (paid 60) ⟨9,6⟩ 99=(true,true,false) ∧
    run (paid 60) ⟨9,6⟩ 100=(false,false,false) ∧
    run (paid 60) ⟨9,5⟩ 60=(true,true,false) ∧
    run (paid 60) ⟨9,4⟩ 60=(true,false,true) ∧
    run (paid 60) ⟨10,0⟩ 60=(true,false,true) ∧
    run (paid 60) ⟨9,6⟩ 60 {req with denial:=none}=(true,false,true) ∧
    stopAt {paid 60 with prevented:=false}=some {span with prevents:=false} ∧
    run {paid 60 with prevented:=false} ⟨9,6⟩ 60=(true,true,false) := by
  repeat' first | apply And.intro | rfl

def lateReply (u : Moment) (amount := 40) : Request :=
  {req with reply:=some ⟨{refusalOfPaper.address with whenAt:=u},some amount,false,none⟩}

theorem conditions :
    stopAt {paid 60 with correctTime:=false}=none ∧
    stopAt {paid 60 with offer:={scheduled.offer with place:=2}}=none ∧
    stopAt {paid 60 with paid:=[{prior 60 with uid:=10}]}=none ∧
    stopAt {paid 60 with paid:=[{prior 60 with time:=⟨5,2⟩}]}=none ∧
    stopAt {paid 60 with cured:=some ⟨9,9⟩}=none ∧
    stopAt {paid 60 with cured:=some ⟨10,0⟩}=some span ∧
    stopAt (paid 60) (lateReply ⟨9,4⟩)=none ∧
    stopAt (paid 60) (lateReply ⟨9,9⟩)=none ∧
    stopAt (paid 60) (lateReply ⟨10,0⟩)=some span ∧
    stopAt (paid 60) (lateReply ⟨9,9⟩ 41)=some span ∧
    (blocked (paid 60) (lateReply ⟨9,9⟩) Receipt.Trials.a .general ⟨9,9⟩).isSome=true ∧
    stopAt {paid 60 with offer:={scheduled.offer with received:=true}}=none := by
  repeat' first | apply And.intro | rfl

def free (i : Nat) := {paid 60 with cured:=some ⟨9,i⟩}
def conditionsAt (a : Tender) (q := req) :=
  (Receipt.late (checked a q) Receipt.Trials.a .general,
   Receipt.hold (checked a q) Receipt.Trials.a)

theorem earlyEnd :
    conditionsAt (free 4) = (false,none) ∧ conditionsAt (free 5) = (false,none) ∧
    conditionsAt (free 6) = (true,some 40) ∧
    conditionsAt (paid 60) (lateReply ⟨9,4⟩) = (false,none) ∧
    conditionsAt {free 4 with cut:=refusalOfPaper.address.whenAt} = (true,some 40) ∧
    run (free 4) ⟨9,6⟩ 60 = (true,false,true) ∧
    run (free 9) ⟨9,6⟩ 60 = (true,true,false) ∧
    run (free 9) ⟨9,9⟩ 60 = (true,false,true) ∧
    run (free 9) ⟨9,7⟩ 60 (lateReply ⟨9,7⟩) = (true,false,true) ∧
    run (free 7) ⟨9,7⟩ 60 (lateReply ⟨9,9⟩) = (true,false,true) ∧
    run (free 9) ⟨9,7⟩ 60 (lateReply ⟨9,7⟩ 41) = (true,true,false) ∧
    run (paid 60) ⟨9,6⟩ 60 (lateReply ⟨9,9⟩) = (true,true,false) ∧
    run (paid 60) ⟨9,9⟩ 60 (lateReply ⟨9,9⟩) = (true,false,true) := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Cooperate.Portion.Examples
