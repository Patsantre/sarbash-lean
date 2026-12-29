import Dogma.GuaranteeInside
import Dogma.GuaranteeArithmetic
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
namespace Dogma.Guarantee.Revision.Calendar

def SameThrough (cut : Moment) (f h : Feed) :=
  ∀ k d, d≤cut.day → f k d=h k d

theorem locality {cut f h} (agree : SameThrough cut f h) (d : Nat) (le : d≤cut.day)
    (q : Price) : q.eval f d=q.eval h d := by
  induction q <;> simp [Obligations.IndependentGuarantee.Quantity.eval,agree _ _ le, *]

theorem constantThrough {cut f h} (agree : SameThrough cut f h) (d : Nat) (le : d≤cut.day)
    (q : Price) : Settlement.resolve f d q=Settlement.resolve h d q := by
  simp only [Settlement.resolve,locality agree d le]

theorem asWas {g cut known} (dated : priorCut g cut known=true)
    {p a c v} (before : reached p a c v cut=false)
    (f es u via x n) :
    pairAt g f p a es c v cut known u via x=some ⟨n,some n⟩ ↔
      Settlement.Calculates f cut.day g.quantity n := by
  simp [pairAt,dated,before,Option.map_eq_some',Settlement.calculates]

theorem noProposal {g cut known} (dated : priorCut g cut known=true)
    {p : Proposal} (early : p.delivered.through cut=false)
    (f a es c v u via x) :
    pairAt g f p a es c v cut known u via x=
    (Settlement.resolve f cut.day g.quantity).map fun n => Pair.mk n (some n) := by
  simp [pairAt,dated,reached,early]

theorem past (g f h p a es c v cut known u via x) (agree : SameThrough cut f h) :
    pairAt g f p a es c v cut known u via x =
    pairAt g h p a es c v cut known u via x := by
  cases r : reached p a c v cut with
  | false =>
    simp only [pairAt,r,if_false,constantThrough agree cut.day (Nat.le_refl _) g.quantity]
  | true =>
    have hp := ((Bool.and_eq_true ..).mp r).1
    change p.delivered.through cut=true at hp
    rw [Moment.through_iff] at hp
    have hd : p.delivered.day ≤ cut.day := by omega
    simp only [pairAt,r,if_true,growth,assessed,constantThrough agree p.delivered.day hd g.quantity]

theorem noProjection (g f p a es c v cut known u via x)
    (late : cut.through known=false) : pairAt g f p a es c v cut known u via x=none := by
  simp [pairAt,priorCut,late]



def recall (g : Undertaking) (p : Proposal) (a : Authority) (es : List Key)
    (cs : List Consent) (cut : Moment) (v : Clock) :=
  p.action==Change.cancel && decideChange {g with quantity:=.fixed 0} p a 0 es cs cut v
    ==Decision.granted

theorem anyPrice (g p a es cs cut v n) :
    recall g p a es cs cut v=true ↔ p.action=.cancel ∧
    decideChange {g with quantity:=.fixed n} p a n es cs cut v=.granted := by
  have old (w : Power) : permits 0 .cancel w = permits n .cancel w := by cases w <;> rfl
  rw [recall,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  apply and_congr_right
  intro h
  simp only [approval_iff,power_iff,Settlement.fixedAmount,h,old]

theorem chosen {g f p a es cs cut v n z}
    (ok : assessed g f p a es cs cut v=some (n,z)) (act : p.action=.cancel) :
    recall g p a es cs cut v=true ↔ z=.granted := by
  rw [anyPrice _ _ _ _ _ _ _ n,((assessed_iff ..).mp ok).2]
  exact and_iff_right act

end Dogma.Guarantee.Revision.Calendar
