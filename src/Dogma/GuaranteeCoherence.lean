import Dogma.GuaranteeProject
import Dogma.GuaranteePastTests
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Settlement
open Revision

def SameAmount (f : Feed) (q r : Price) := ∀ d, resolve f d q=resolve f d r

theorem construction (v g s r x k f t)
    (ap : applied v g s r x k f t=true) :
    Determined f t.day g.quantity s.back.paid := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ok⟩ := (applied_iff ..).mp ap
  exact determined _ _ _ _ ok

theorem sameApplication (v g s r x k f t q) (eq : SameAmount f g.quantity q) :
    applied v {g with quantity:=q} s r x k f t=applied v g s r x k f t := by
  simp only [applied,triggered,eq t.day]
  rfl

theorem sameSettlement (p : File) (a e t f m q) (eq : SameAmount f p.original.quantity q)
    (edition : issuedFor {p with original:={p.original with quantity:=q}} a=issuedFor p a) :
    run {p with original:={p.original with quantity:=q}} a e t f m = run p a e t f m := by
  simp only [run,edition,eq e.time.day]
  rfl

theorem sameReview (g f q p a es cs cut v) (eq : SameAmount f g.quantity q) :
    assessed {g with quantity:=q} f p a es cs cut v=assessed g f p a es cs cut v := by
  simp only [assessed,eq p.delivered.day]

theorem sameGrowth (g f q p a es c v) (eq : SameAmount f g.quantity q) :
    growth {g with quantity:=q} f p a es c v=growth g f p a es c v := by
  simp only [growth,sameReview g f q _ _ _ _ _ _ eq]

theorem twoBases (g f q p a es c v cut known u via x) (eq : SameAmount f g.quantity q) :
    pairAt {g with quantity:=q} f p a es c v cut known u via x=
      pairAt g f p a es c v cut known u via x ∧
    Calendar.formulaAt {g with quantity:=q} f p a es c v cut known u via x=
      Calendar.formulaAt g f p a es c v cut known u via x := by
  constructor
  · simp only [pairAt,sameGrowth g f q _ _ _ _ _ eq,eq cut.day]
    rfl
  · simp only [Calendar.formulaAt,sameGrowth g f q _ _ _ _ _ eq,eq cut.day]
    rfl

namespace Trial
def pairBoth (q : Price) (t : Moment) :=
  let g := {bank with quantity:=q}
  let a := Calendar.Trial.permit
  let p := Calendar.Trial.proposal
  (pairAt g silent p a [9] letter .receipt t t .purpose .directly none,
    Calendar.formulaAt g silent p a [9] letter .receipt t t .purpose .directly none)

def direct (q : Price) := applied .applicant {bank with quantity:=q} site order bill 14 silent ⟨9,1⟩

theorem sameHundred (f : Feed) : SameAmount f fixed cancelled :=
  fun d => (always d f).2.1.symm

theorem allReadings :
    direct cancelled=true ∧ direct constant=true ∧ direct need=false ∧
    pairBoth cancelled ⟨12,1⟩=(some ⟨100,some 100⟩,some ⟨100,some 100⟩) ∧
    pairBoth cancelled ⟨14,2⟩=(some ⟨120,some 100⟩,some ⟨120,some 100⟩) ∧
    pairBoth need ⟨12,1⟩=(none,none) ∧ pairBoth need ⟨14,2⟩=(none,none) ∧
    test cancelled=.ok (0,0,100) := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Guarantee.Settlement
