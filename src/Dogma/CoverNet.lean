import Dogma.CoverReturn
set_option autoImplicit false
namespace Dogma.Redress.Release.Worth.Ending
open Exchange.Batch (Entries seen)

theorem sameEntry (x ys t b) (p : Title x ys t b) (e) :
    b.direct e=(refund x.a.c.facts).direct e := by
  obtain ⟨k,_,d,u,v,g,j,_⟩ := linked _ _ _ _ p
  simp [Bond.direct,k,d,u,v,g,j,refund,entry,first]

theorem sameTotal (x ys t b) (p : Title x ys t b) (xs : Entries) (u : Moment) :
    volume b u xs=volume (refund x.a.c.facts) u xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp only [volume,ih,sameEntry x ys t b p e]

theorem total (x ys t b m) (p : refundCase x ys t=.due b m) :
    let s := x.a.c.facts
    let y := accounting s (seen ys t)
    m.credited+m.extra=y.priceBack ∧ m.credited+m.openAmount=b.units ∧
    (m.openAmount=0 ∨ m.extra=0) ∧
    ∃ r,x.record=some r ∧ r.what.held+m.credited+m.openAmount=y.advance := by
  obtain ⟨h,rfl⟩ := (justified ..).mp p
  obtain ⟨_,_,_,_,_,_,_,r,a,_,k⟩ := linked _ _ _ _ h
  have u := sameTotal _ _ _ _ h (seen ys t) x.a.c.facts.reckoning
  have v : Balances b.units (volume b x.a.c.facts.reckoning (seen ys t))
      (payable x.a.c.facts b ys t) := (settle_iff ..).mp rfl
  exact ⟨v.2.1.trans u,v.1,v.2.2,r,a,by
    rw [Nat.add_assoc,v.1]; exact k⟩

theorem different (x ys t b m) (p : refundCase x ys t=.due b m) :
    b.key≠x.a.c.facts.loss ∧ b.key≠x.a.c.facts.fine ∧
    ∀ e, Qualifies b e → ¬Qualifies (entry x.a.c.facts x.a.c.facts.loss b.units) e ∧
      ¬Qualifies (entry x.a.c.facts x.a.c.facts.fine b.units) e := by
  have g := (justified ..).mp p |>.1
  have k := linked _ _ _ _ g |>.1
  have s := g.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u,_⟩ := s
  rw [←EventKeys.distinct_iff] at u
  simp [EventKeys.distinct] at u
  have a : b.key≠x.a.c.facts.loss := by
    rw [k]; exact Ne.symm u.2.2.2
  have d : b.key≠x.a.c.facts.fine := by
    rw [k]; exact Ne.symm u.2.2.1.2
  exact ⟨a,d,fun _ e => ⟨fun z => a (e.2.1.symm.trans z.2.1),
    fun z => d (e.2.1.symm.trans z.2.1)⟩⟩

end Dogma.Redress.Release.Worth.Ending
