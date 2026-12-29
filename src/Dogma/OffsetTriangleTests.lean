import Dogma.OffsetTriangleForms
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000
namespace Dogma.Offset.Triangle.Trials
open Cession Cut Forms

def atFive (v : View) (arises : Nat) (mat : Term := .missing)
    (basis := 1) (priorUse := true) (early := false) (relax := false) :=
  screen ⟨v,relax,.await⟩ ⟨day basis,day arises,mat,early,priorUse⟩ (.received (day 3)) (day 5)
theorem four :
    atFive .realBefore 4=.no ∧ atFive .list321 4=.yes ∧ atFive .words322 4=.yes ∧
    atFive .realBefore 2=.yes ∧ atFive .realBefore 3=.no ∧ atFive .codeStrict 3=.yes ∧
    atFive .list321 3 .demand 3=.no ∧ atFive .words322 3 .demand 3=.yes ∧
    atFive .words322 2 (.on (day 3))=.no ∧ atFive .realBefore 2 (.on (day 2))=.yes ∧
    atFive .words322 6=.no ∧
    atFive .realBefore 2 .demand 1 false=.no ∧ atFive .codeStrict 2 .demand 1 false=.yes ∧
    atFive .realBefore 2 (.on (day 4)) 1 true true=.no ∧
    atFive .realBefore 2 (.on (day 4)) 1 true true true=.yes ∧
    atFive .realBefore 2 (.on (day 4)) 1 false true true=.no := by
  repeat' first | apply And.intro | rfl

def within (pos : Nat) :=
  screen {} ⟨day 1,day 1,.on ⟨3,pos⟩,false,true⟩ (.received ⟨3,2⟩) ⟨3,4⟩
def position (timing : Moment) :=
  Cut.boundary (mail [letter 20 (day 15),letter 20 timing,letter 40 (day 7)]) move (day 20)
def deal := file 9 9 9 60 10
def prepay := {deal with mayPay:=true}
def alternative (xs : List Mail.Letter) (known := true) := {deal with mail:=mail xs known}
def judge (v : Cut.Reading) (f : File) (n : Item Statement) :=
  (acquire f.price (day 20)).map (fun s => permit v f s n (day 20))

theorem delivery :
    within 1=.yes ∧ within 2=.no ∧ within 3=.no ∧
    position (day 10)=.received (day 10) ∧ position (day 16)=.received (day 15) ∧
    judge {} deal (statement 40)=some .no ∧ judge {} prepay (statement 40)=some .yes ∧
    judge {} (alternative [letter 20 (day 9)]) (statement 40)=some .no ∧
    judge {} (alternative [letter 20 (day 10),letter 30 (day 9)]) (statement 40)=some .no ∧
    judge {} (alternative [] false) (statement 40)=some .unknown ∧
    judge {} (alternative []) (statement 40)=some .unknown ∧
    judge {missing:=.notYet} (alternative [] false) (statement 40)=some .unknown ∧
    judge {missing:=.notYet} (alternative []) (statement 40)=some .yes ∧
    judge {missing:=.notYet} (alternative [letter 40 (day 9)]) (statement 40)=some .yes ∧
    judge {} {prepay with available:=.unknown} (statement 40)=some .unknown := by
  repeat' first | apply And.intro | rfl

def event (f : File) (n : Item Statement) (t := day 20) :=
  (post {} f n (day 20) t).map (fun r => encode r.1 r.2)
theorem directions :
    event deal (statement 40)=none ∧
    event prepay (statement 40)=some full ∧ event prepay (statement 40 20)=none ∧
    event prepay (statement 40) (day 19)=none ∧
    event prepay (statement 40 30 19)=none ∧
    event prepay {statement 40 with what:={(statement 40).what with received:=none}}=none ∧
    event {prepay with counter:={prepay.counter with b:={prepay.counter.b with debtor:=30}}} (statement 40)=none ∧
    event {prepay with counter:={prepay.counter with b:={prepay.counter.b with creditor:=11}}} (statement 40)=none ∧
    event {prepay with price:={prepay.price with wire:=some (wire 10 30)}} (statement 40)=none ∧
    event {prepay with price:={prepay.price with wire:=some {wire 10 with time:=move.date}}} (statement 40)=none ∧
    event {prepay with exceptions:=[.alimony]} (statement 40)=none ∧
    event {prepay with counter:={prepay.counter with expiry:=some (day 19)}} (statement 40)=none := by
  repeat' first | apply And.intro | rfl

def openRight (f : File) := possible {} f (day 20)
def atRisk (v : Liability) (f : File) (xs : List Key) :=
  risk v f (openRight f) xs true
theorem assumption :
    openRight deal=false ∧ openRight prepay=true ∧ atRisk .general prepay [9]=true ∧ atRisk .accepted prepay [9]=false ∧
    atRisk .accepted prepay [7]=true ∧ atRisk .accepted prepay []=true ∧
    openRight (file 9 11 0 60 10)=false ∧
    (acquire (file 9 11 0 60 10).price (day 20)).isSome=true ∧
    (acquire deal.price (day 20)).isSome=true ∧ openRight {deal with price:={deal.price with permitted:=false}}=false ∧
    event prepay (statement 0)=none ∧ event prepay (statement 40)=some full := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Triangle.Trials
