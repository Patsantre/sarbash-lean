import Dogma.IndemnityAct


set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Dogma.Indemnify.Title

def rated (f : File) (r : Rate) := {f with terms:={f.terms with rate:=r}}

theorem sameReview (f r w p es) (h : gross (rated f r) w=gross f w) :
    review (rated f r) p w es=review f p w es := by
  unfold review
  rw [h]
  rfl

theorem samePassing (f r w a p es e) (h : gross (rated f r) w=gross f w) :
    transfer (rated f r) a p w es e=transfer f a p w es e := by
  unfold transfer
  rw [sameReview f r w p _ h]
  rfl

theorem unequalCover (f w p es) (h : gross f w≠some f.damage.gross) :
    review f p w es=none := by
  cases k : review f p w es with
  | none => rfl
  | some z => exact False.elim (h ((accounted ..).mp k).1)

namespace Trials
open Indemnify.Trials (window)
def ratedCase (r) (d := 100) :=
  trace (rated (file d 100) r) act .afterFull [] (fund 10 1 d)

theorem equivalent :
    let granted := some (3,1,100,0)
    ratedCase (.fraction 10000 none)=granted ∧
    ratedCase (.fraction 10000 (some 100))=granted ∧
    ratedCase (.fixed 100)=granted ∧
    ratedCase (.fixed 99)=none ∧ ratedCase (.fixed 101)=none ∧
    ratedCase (.fraction 10000 (some 99))=none ∧
    ratedCase .missing=none ∧ ratedCase (.ceilingOnly 100)=none ∧
    ratedCase (.fixed 100) 101=none ∧
    ratedCase (.fraction 10000 (some 100)) 101=none ∧
    ratedCase (.fraction 10000 none) 101=granted ∧
    trace (rated x (.fixed 100)) act .afterFull [fund 10 1 40] (fund 10 2 60)=granted ∧
    trace (rated x (.fixed 100)) act .afterFull [fund 10 1 100] (fund 10 2 100)=none ∧
    inspect (rated x (.fraction 10000 (some 100))) course=some ⟨0,0,60,40,40,40⟩ := by
  intro z; repeat' first | apply And.intro | rfl
end Trials
end Dogma.Indemnify.Title
