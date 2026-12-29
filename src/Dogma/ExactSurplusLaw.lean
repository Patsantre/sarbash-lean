import Dogma.ExactSurplus
set_option autoImplicit false
namespace Dogma.Redress.Release.Later.Extra.Quantity
open JointAnswer (Pair)
theorem oneVisible {s : Sheet} {p q f t} (u : Additional s p q f t)
    {b c : Bill} {w z : Wire} (hb : b ∈ s.bills) (hc : c ∈ s.bills)
    (hw : w ∈ rows s f t b) (hz : z ∈ rows s f t c) (eq : w.uid = z.uid) :
    w = z ∧ b = c := by
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,_,_,_,tr,_⟩,_,_,ok,_⟩ := u
  have mem (d : Bill) (e : Wire) (m : e ∈ rows s f t d) :
      e ∈ (Accepted.Back.roll f t).awards := by
    obtain ⟨a,_,_,_,_,_,u,_⟩ := (Accepted.part_iff ..).mp (List.mem_filter.mp m).1
    exact List.mem_filter.mpr ⟨a,u⟩
  have same := Trace.unique_id tr (mem b w hw) (mem c z hz) eq
  subst z
  exact ⟨rfl,uniqueBill ok.2.1 hb hc
    (((row_iff ..).mp hw).2.1.symm.trans ((row_iff ..).mp hz).2.1)⟩

theorem possible (v s p q f t) :
    (∃ a, a ∈ allow v s p q f t) ↔ Additional s p q f t := by
  constructor
  · rintro ⟨a,m⟩
    exact ((allow_iff ..).mp m).1
  intro h
  have j := h.2.2.2.2.2.2
  obtain ⟨e,k⟩ := PlaceRelease.possible _ j.1
  have g : f.decision.what.finalReceipt ≠ .conflict := by
    rcases j.2 with ⟨b,_⟩|⟨b,_⟩ <;> simp [b]
  obtain ⟨r,z⟩ := PlaceRelease.possible _ g
  exact ⟨_,(generated ..).mpr ⟨h,r,e,z,k,rfl⟩⟩


theorem portionOnly {v s p q f t a} (m : Grounded v s p q f t a) :
    0 < surplus f ∧ surplus f + f.order.claim.units=f.goods.act.what.units ∧
    a.current.debt=a.current.tender.obligation ∧
    a.current.units=(match a.current.debt with
      | .ended => some 0
      | .remains => some f.order.claim.units
      | .noConclusion => none) := by
  obtain ⟨h,_,_,_,_,_,_,_,x,y⟩ := m
  have n := h.2.1
  have z : outstanding f p a.current.tender=0 := by
    unfold outstanding
    split <;> omega
  have r : a.current.debt=a.current.tender.obligation := by simp [x,original,z]
  refine ⟨by unfold surplus; omega,by unfold surplus; omega,r,?_⟩
  rw [r,y]
  unfold openUnits
  cases a.current.tender.obligation <;> simp [z]




theorem refused {v s p q f t a} (m : Grounded v s p q f t a)
    (refusal : f.decision.what.finalReceipt=.no) (reading : v ≠ .quotation) :
    (a.current.debt=.ended ↔ Authorized p f a.scope ∧ Full s f (p.payUntil.time f t)) ∧
    (a.current.debt=.remains ↔ ¬(Authorized p f a.scope ∧ Full s f (p.payUntil.time f t))) ∧
    (a.current.units=some f.order.claim.units ↔
      ¬(Authorized p f a.scope ∧ Full s f (p.payUntil.time f t))) := by
  obtain ⟨_,_,r,w⟩ := portionOnly m
  obtain ⟨h,_,_,_,b,allow,_,now,_⟩ := m
  have rem := now.2.2.2.2.2.1
  have paid := now.2.2.2.2.2.2
  have no : b=false := by rw [refusal] at allow; cases b <;> first | rfl | contradiction
  have rem := rem.mpr (Or.inl ⟨no,reading⟩)
  have pos := Nat.ne_of_gt h.1
  rw [w,r,←paid]
  cases e : a.current.tender.paymentReleases <;>
    simp [Pair.obligation,e,rem,pos.symm]

theorem usual {v s p q f t a} (m : Grounded v s p q f t a)
    (refusal : f.decision.what.finalReceipt=.no) (reading : v ≠ .quotation)
    (law : p.rule ≠ .replace) :
    a.current.debt=.remains ∧ a.current.units=some f.order.claim.units ∧
    a.current.tender.paymentReleases=false := by
  have r := refused m refusal reading
  have n : ¬(Authorized p f a.scope ∧ Full s f (p.payUntil.time f t)) := fun e =>
    law e.1.1
  obtain ⟨_,_,_,_,_,_,_,now,_⟩ := m
  exact ⟨r.2.1.mpr n,r.2.2.mpr n,Bool.eq_false_iff.mpr (fun h =>
    n (now.2.2.2.2.2.2.mp h))⟩

theorem payment {v s p q f t a} (m : Grounded v s p q f t a) :
    (a.current.tender.paymentReleases = true ↔
      Authorized p f a.scope ∧ Full s f (p.payUntil.time f t)) ∧
    (a.current.tender.act.paidBoth = true ↔ BothPaid s f t) := by
  obtain ⟨_,_,_,_,_,_,_,now,_⟩ := m
  exact ⟨now.2.2.2.2.2.2,now.2.2.2.1⟩

theorem exception {ss v s u f t b a} (m : New ss v s u f t b a)
    (z : a.current.tender.paymentReleases = true) :
    b = true ∧ u.clause.pact.deal = f.order.claim.deal ∧
      u.clause.pact.debt = f.order.claim.key ∧
      ∃ ok, (PlaceRelease.place f).allows ok = true ∧
        PlaceRelease.Pattern.mk (!ok) (Accepted.late f) f.faulty ∈ u.surplus := by
  have g := m.2.2
  obtain ⟨⟨i,r,_⟩,_⟩ := (payment g).1.mp z
  apply (Extra.pact_iff u f b g.1.2.1).mp
  exact ⟨a.scope,g.2.1,by simp [right,i,r]⟩

end Dogma.Redress.Release.Later.Extra.Quantity
