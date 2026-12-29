import Dogma.ReserveEnd
set_option autoImplicit false
namespace Dogma.Reserve.Tests

def pact : Pact := ⟨true,1,2,3,.money 1,4,5,⟨3,9⟩⟩
def payment : Wire := ⟨1,2,3,.money 1,⟨1,0⟩,10⟩
def instruction : Order := ⟨1,4,3,⟨3,1⟩,false⟩
def rental (currency party event : Nat) : File :=
  ⟨pact,payment,⟨4,party,3,.money currency,8,.loss⟩,⟨2,0⟩,false,⟨1,event,⟨3,0⟩⟩,none⟩
def base := rental 1 2 5
def penalty (n : Nat) (directed : Option Order) :=
  {base with due:={base.due with amount:=n,basis:=.penalty},instruction:=directed}
def t := Moment.mk 4 1
theorem conditions :
    ordinary pact payment t=some (3,2,0,false,false) ∧
    given pact {payment with payee:=2} t=false ∧
    given pact {payment with payer:=3} t=false ∧
    given pact {payment with deal:=2} t=false ∧
    given {pact with agreed:=false} payment t=false ∧
    given pact payment ⟨0,3⟩=false ∧
    draw .automatic .independent base ⟨2,0⟩=0 ∧
    draw .automatic .independent base t=8 ∧
    draw .automatic .independent {base with due:={base.due with basis:=.difference1062}} t=8 ∧
    draw .automatic .independent {base with born:=⟨3,1⟩} t=0 ∧
    draw .automatic .independent (rental 2 2 5) t=0 ∧
    draw .automatic .independent (rental 1 7 5) t=0 ∧
    draw .automatic .independent (rental 1 2 6) t=0 ∧
    draw .automatic .independent {base with due:={base.due with id:=8}} t=0 ∧
    draw .automatic .independent {base with trigger:={base.trigger with deal:=9}} t=0 ∧
    draw .automatic .independent {base with due:={base.due with creditor:=7}} t=0 := by
  repeat' first | apply And.intro | rfl
theorem twoReadings :
    draw .automatic .independent (penalty 6 none) t=6 ∧
    draw .exercise .independent (penalty 6 none) t=0 ∧
    draw .exercise .independent (penalty 6 (some instruction)) ⟨3,0⟩=0 ∧
    draw .exercise .independent (penalty 6 (some instruction)) ⟨3,1⟩=6 ∧
    draw .exercise .independent (penalty 6 (some {instruction with author:=2})) t=0 ∧
    draw .exercise .independent (penalty 6 (some {instruction with atTime:=⟨2,1⟩})) t=0 ∧
    draw .exercise .independent (penalty 3 (some instruction)) t=3 ∧
    draw .exercise .nested (penalty 3 (some instruction)) t=0 ∧
    draw .exercise .nested {(penalty 3 (some instruction)) with loss:=true} t=3 ∧
    settle .exercise .independent (penalty 6 none) t none .none=some ⟨0,0,10,0,false⟩ ∧
    settle .exercise .independent (penalty 6 (some instruction)) t (some ⟨3,0⟩) .none=some ⟨0,0,0,10,true⟩ := by
  repeat' first | apply And.intro | rfl

open Backing.Carry.Tests (lease damages)
def repair : File :=
  let i := damages.work
  let d := damages.deal
  let p := damages.against
  let q := damages.dueTo
  ⟨⟨Backing.Carry.continueWith lease,d,p,q,.money 1,i,5,⟨7,0⟩⟩,
    ⟨d,p,q,.money 1,⟨1,0⟩,lease.reserved⟩,
    ⟨i,p,q,.money 1,damages.amount,.loss⟩,damages.onDate,damages.caused,
    ⟨d,5,damages.onDate⟩,none⟩
def second (d : Moment) : Redirect := .agreed 9 ⟨9,10,20,.money 1,40,.payment⟩ d
def result (a : Redirect) := settle .automatic .independent repair ⟨9,0⟩ (some ⟨6,0⟩) a
theorem carry :
    Backing.Carry.Tests.check lease=some (60,0,40,false) ∧
    result .none=some ⟨60,0,0,40,true⟩ ∧
    result .unknown=none ∧ result (second ⟨5,1⟩)=some ⟨60,40,0,0,true⟩ ∧
    result (second ⟨5,3⟩)=none ∧
    result (.agreed 8 repair.due ⟨5,1⟩)=none ∧
    result (.agreed 9 ⟨9,11,20,.money 1,40,.payment⟩ ⟨5,1⟩)=none ∧
    result (.agreed 9 ⟨9,10,20,.money 1,4,.payment⟩ ⟨5,1⟩)=some ⟨60,4,0,36,true⟩ := by
  repeat' first | apply And.intro | rfl

def closeTime := some (Moment.mk 4 0)
def answer (f : File) (d : Nat) := do
  let s ← observe .automatic .independent f ⟨d,0⟩ closeTime
  return [s.fund.held,s.fund.used,s.present,s.fund.back]

def direction (d e n : Nat) (f : Wire) := do
  let a ← settle .automatic .independent (rental 1 2 e) ⟨d,0⟩ closeTime .none
  let p := paidBack pact (if a.used=8 then ⟨3,0⟩ else ⟨4,0⟩) ⟨d,0⟩ a.back {f with sent:=n}
  return [a.held,a.back-p,p,a.used,a.closed.toNat]
def refund : Wire := ⟨1,3,2,.money 1,⟨5,0⟩,2⟩

theorem dates :
    direction 3 5 2 refund=some [0,2,0,8,1] ∧
    direction 4 5 2 refund=some [0,2,0,8,1] ∧
    direction 5 5 2 refund=some [0,0,2,8,1] ∧
    direction 5 5 2 {refund with payee:=7}=some [0,2,0,8,1] ∧
    direction 3 6 2 refund=some [10,0,0,0,0] ∧
    direction 4 6 2 refund=some [0,10,0,0,1] ∧
    direction 5 6 2 refund=some [0,8,2,0,1] := by
  repeat' first | apply And.intro | rfl

theorem lateWire (r v) (x : File) (t u c) (h : x.pact.untilDay.earlier x.funding.time=true) :
    settle r v x t u c=none := by
  have q : x.funding.time.through x.pact.untilDay=false := by
    rw [Moment.before_iff] at h
    apply Bool.eq_false_iff.mpr
    intro now
    rw [Moment.through_iff] at now
    omega
  simp [settle,given,q]

def displaced (p : Person) :=
  {repair with pact:={repair.pact with giver:=p},funding:={repair.funding with payer:=p}}
theorem linked :
    Backing.Carry.Tests.check lease=some (60,0,40,false) ∧
    draw .automatic .independent (displaced 10) ⟨6,0⟩=60 ∧
    Backing.Carry.Tests.check Backing.Carry.Tests.special=none ∧
    draw .automatic .independent (displaced 11) ⟨6,0⟩=0 ∧
    settle .automatic .independent (displaced 11) ⟨9,0⟩ (some ⟨6,0⟩) .none=none ∧
    settle .automatic .independent (displaced 11) ⟨9,0⟩ (some ⟨6,0⟩)
      (.agreed 9 ⟨9,11,20,.money 1,70,.payment⟩ ⟨5,1⟩)=none ∧
    settle .automatic .independent {base with funding:={payment with time:=⟨5,1⟩}} ⟨6,1⟩ none
      (.agreed 9 ⟨9,2,3,.money 1,7,.payment⟩ ⟨3,8⟩)=none ∧
    settle .automatic .independent {base with funding:={payment with time:=⟨3,9⟩}} ⟨6,1⟩ none
      (.agreed 9 ⟨9,2,3,.money 1,7,.payment⟩ ⟨3,8⟩)=some ⟨0,7,0,3,true⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Reserve.Tests
