import Dogma.PledgeBelongs
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Personal.Transfer.Collateral.Damage.Denial

theorem signature (i v s a) (ok : Decision i v s=.ok (some a)) :
    i.data.signed.through i.facts.starts=true ∧
    ∃ o, i.offer=some o ∧ i.data.born.through o.request.offered.time=true ∧
    (o.request.offered.what.giver=i.file.payment.i.surety →
      i.data.signed.through o.request.offered.time=true) ∧
    ∃ d, Identified i v o d i.file.payment.move.date := by
  obtain ⟨_,_,⟨signed,_,_,_,_,_,date⟩,result⟩ := (recognized ..).mp ok
  refine ⟨signed,?_⟩
  cases a with
  | declinedAll =>
    obtain ⟨o,h,_,d⟩ := (all_iff ..).mp result
    exact ⟨o,h,(date _ h).1,(date _ h).2,d⟩
  | declinedOwn =>
    obtain ⟨_,o,h,_,_,_,_,_,_,d⟩ := (own_iff ..).mp result
    exact ⟨o,h,(date _ h).1,(date _ h).2,d⟩

namespace Check
open Trial
def late (n : Nat) (sign : Bool) :=
  let i := requestAt n
  let t : Moment := ⟨2,2⟩
  {i with data:=if sign then {i.data with signed:=t} else {i.data with born:=t}}

def dates (i : Input) : List (Except Fault (Option Effect)) :=
  [Timing.allRefusals,.atRefusal,.bothActs].map fun v => Decision i v .alsoLiability
def miss : List (Except Fault (Option Effect)) := [.error .chronology,.error .chronology,.error .chronology]
theorem contradictory :
    dates (late 10 true)=miss ∧ dates (late 10 false)=miss ∧
    dates (late 5 true)=miss ∧ dates (late 5 false)=miss ∧
    read (late 10 true) .bothActs .whole ⟨2,1⟩=some .declinedAll ∧
    dates (atPos 0 10)=[.ok (some .declinedAll),.ok none,.ok none] ∧
    dates (atPos 0 10 0)=[.ok (some .declinedAll),.ok (some .declinedAll),.ok none] ∧
    dates (atPos 1 10)=[.ok (some .declinedAll),.ok (some .declinedAll),.ok (some .declinedAll)] := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Personal.Transfer.Collateral.Damage.Denial
