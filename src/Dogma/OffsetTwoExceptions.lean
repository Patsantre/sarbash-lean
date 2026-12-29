import Dogma.AuthorityTime
import Dogma.OffsetAssignment
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Offset.Triangle.ByAssignment
open Cession




theorem different (u v f n t cut s z) (ok : file u v f n t cut=.ok (some (s,z))) :
    let m := f.price.event.move
    Links f s n ∧ reciprocal f.counter.b s.acquired.b=false ∧
    f.counter.b.debtor=m.old ∧ n.what.toParty=m.next ∧ m.old≠m.next ∧
    ∀ (r : Offset.Reading) (y : Pair) clock size day,
      y.active.b=f.counter.b → y.passive.b=s.acquired.b →
      address r.parties y=false ∧ Delegated.account r y clock size day=none := by
  obtain ⟨_,a,b,_,⟨l,_,_⟩,_⟩ := (filed ..).mp ok
  obtain ⟨no,miss⟩ := lost _ _ _ _ ((acquire_iff ..).mpr ⟨a,b⟩) ((links_iff ..).mpr l)
  obtain ⟨_,d,_,h,c,_⟩ := (show Links _ _ _ from l)
  rw [d,h] at miss
  refine ⟨l,no,d,h,Ne.symm miss,?_⟩
  intro r y clock size day f1 f2
  have neq : y.active.b.debtor≠y.passive.b.creditor := by rw [f1,f2,d,c];exact Ne.symm miss
  constructor
  · simp [address,neq]
  cases hx : Delegated.account r y clock size day with
  | none => rfl
  | some rem =>
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,k⟩,_⟩ := (Delegated.result ..).mp hx
    exact False.elim (neq k.2.2.2.1)

theorem remaining (u v f n t cut s z) (ok : file u v f n t cut=.ok (some (s,z))) :
    paid f.price+s.prior.b.units+z.left+z.net=f.price.initial.b.units ∧
    z.counter+z.net=f.counter.b.units ∧ z.left+z.net=s.acquired.b.units ∧
    z.cash=paid f.price ∧ 0<z.net ∧ z.net≤n.what.amount ∧
    (z.net=n.what.amount ∨ z.left=0 ∨ z.counter=0) := by
  obtain ⟨a,b,c,d,e⟩ := balance _ _ _ _ _ _ _ ((post_iff ..).mpr ((filed ..).mp ok).2)
  exact ⟨by rw [←d,a],b,c,d,e⟩

theorem whenUsable (u v f t) (ok : consult u v f t=.ok .yes) :
    timing v f (Cut.boundary f.mail f.price.event.move t) t=.yes ∧
    ∀ d, Cut.boundary f.mail f.price.event.move t=.received d → v.view=.realBefore →
      f.price.initial.terms.due.earlier d=true ∨ f.mayPay=true ∧ (byThen f).earlier d=true := by
  obtain ⟨_,_,_,_,ans⟩ := (usable ..).mp ok
  have h := ((filed ..).mp ans).2.2.2.2.1.2.2.1
  exact ⟨h,((timing_iff ..).mp h).2.2⟩
end Dogma.Offset.Triangle.ByAssignment
