import Dogma.OffsetExchangeTrialTests
set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 6000000
namespace Dogma.Offset.Register.Exchange.Same
open Audit

theorem volumeOfCopy (r p e i x y t a b) (ok : trial r p e i x y t=some (a,b)) :
    ∃ k c f, r.copies k=some c ∧ c.act=i ∧ r.acts i=some f ∧
    c.text=f.d.notice.what ∧ x.what.units=y.what.units ∧
    (x.what.units≤f.d.notice.what.amount ∨ p.volume=.entire) ∧
    (p.volume=.entire → x.what.units=f.d.active.b.units ∨ x.what.units=f.d.passive.b.units) := by
  obtain ⟨match_,valid,_⟩ := (casesOfTrial ..).mp ok
  obtain ⟨run,_⟩ := (step_iff ..).mp valid
  cases h : e.what with
  | payment =>
    simp only [inspect,h,cash_iff] at run
    obtain ⟨_,_,_,_,_,_,_,_,bad⟩ := run
    contradiction
  | delivery k who =>
    simp only [inspect,h,delivered_iff] at run
    obtain ⟨c,f,cp,act,_,_,d⟩ := run
    have right := (Mandate.net_iff ..).mp d
    have vol := right.2.2.2.2.2
    have eq := right.2.1
    subst i
    refine ⟨k,c,f,cp,rfl,act,right.1.2.1,match_.2.1,?_,?_⟩
    · rw [← right.1.2.1]
      exact (Portions.debit _ _ _ _ _ ((Portions.posted_iff ..).mpr vol)).2.2.2.2.2
    · intro all
      rw [all] at vol
      simpa only [room,used,Nat.zero_add,Nat.sub_zero] using vol.2.2.2.2

namespace Check
open Trials
def result (v : Portions.Reading) (a b : Item Delivery) :=
  (trial (change true) {volume:=v} receipt 43 a b ⟨3,3⟩).map fun z =>
    (z.1.money 10,z.2.offset 20,left (change true) z.1 10,left (change true) z.2 20)

theorem reading :
    result .capped x y=none ∧ result .exact x y=none ∧
    result .entire x y=some (100,100,some 0,some 0) ∧ result .partialOpen x y=none ∧
    result .capped (reduced x) (reduced y)=some (1,1,some 99,some 99) ∧
    result .exact (reduced x) (reduced y)=some (1,1,some 99,some 99) ∧
    result .entire (reduced x) (reduced y)=none ∧ result .partialOpen (reduced x) (reduced y)=none := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Offset.Register.Exchange.Same
