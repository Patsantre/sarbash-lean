import Dogma.PledgeExpectationTests


set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 13000
namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance

structure Rider where
  term : Amendment Term
  agreedAt : Moment
  deriving Repr, DecidableEq

def dated (x : Lost.Link) (r : Rider) :=
  x.signed == r.term.signature && x.signed.through r.agreedAt &&
    r.agreedAt.through r.term.effective && r.term.effective.earlier x.changed

theorem dates_iff (x r) : dated x r = true ↔
    x.signed = r.term.signature ∧ x.signed.through r.agreedAt = true ∧
    r.agreedAt.through r.term.effective = true ∧ r.term.effective.earlier x.changed = true := by
  simp [dated,and_assoc]

def considerRider (w : From) (l : Lost.Reading) (i : Input) (x : Expectation) (r : Rider)
    (m : Measure) :=
  if dated i.facts r && binding i x (some r.term) then some (review w l i x (some r.term) m) else none

theorem rider_iff (w l i x r m a b) :
    (∃ xs, considerRider w l i x r m = some xs ∧ (a,b) ∈ xs) ↔
    dated i.facts r = true ∧ Supported w l i x (some r.term) m a b := by
  unfold considerRider
  split
  · rename_i h
    have t := ((Bool.and_eq_true ..).mp h).1
    simp [t,review_iff]
  · rename_i no
    exact iff_of_false (by simp) (fun g => no ((Bool.and_eq_true ..).mpr ⟨g.1,(binding_iff ..).mpr g.2.1⟩))

theorem later {w l i x r m xs} (h : considerRider w l i x r m = some xs) :
    r.agreedAt.earlier i.facts.changed = true := by
  by_cases k : dated i.facts r = true
  · obtain ⟨_,_,a,b⟩ := (dates_iff ..).mp k
    simp only [Moment.through_iff,Moment.before_iff] at a b ⊢
    omega
  · simp [considerRider,k] at h

namespace Sample
def additional : Rider := ⟨agreement .unchanged,⟨1,2⟩⟩
def lookedAt (i : Input) (r := additional) :=
  (considerRider .start Lost.law i (expected 3) r .shortfall).map fun xs =>
    xs.map fun p => (p.1.applies,p.1.payable)

theorem threeDates :
    lookedAt ended = some [(.agreed .unchanged,some 5)] ∧
    lookedAt (citizen ended) = some [(.void,some 2)] ∧
    lookedAt priceDrop = some [(.ordinary,some 5)] ∧
    lookedAt ended {additional with term:={additional.term with signature := ⟨1,2⟩}} = none ∧
    lookedAt ended {additional with agreedAt := ⟨1,3⟩} = none ∧
    lookedAt ended {additional with term:={additional.term with effective := ⟨1,3⟩}} = none ∧
    lookedAt ended {additional with agreedAt := ⟨1,0⟩} = none := by
  repeat' first | apply And.intro | rfl
end Sample
end Dogma.Personal.Transfer.Collateral.Damage.Reliance
