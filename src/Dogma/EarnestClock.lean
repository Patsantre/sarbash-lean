import Dogma.EarnestPriceFailure



set_option autoImplicit false
namespace Dogma.Earnest.Bargain.Clock
open Right (Incident)
def expired (x : Case) (u : Moment) :=
  match x.offer.clock with
  | .afterDelivery => payable x u
  | .fixed => x.offer.due.earlier u

theorem criterion (x u) : expired x u=true ↔
    (x.offer.clock=.fixed ∧ x.offer.due.earlier u=true) ∨
    (x.offer.clock=.afterDelivery ∧ Exchange.Linked (exchange x) ∧
      Trace.Admissible (before x u) ∧ 0<x.offer.quantity ∧ x.offer.quantity≤received x u) := by
  cases h : x.offer.clock with
  | fixed => simp [expired,h]
  | afterDelivery => simp [expired,h,byGoods _ _ h]

def held (x : Case) (b : Incident) : Right.Account :=
  let y := x.folder
  let z := tender x b.established
  ⟨y.sale.buyer,y.sale.seller,⟨0,z,0⟩,b.damages-z,y.payment.recipient,y.payment.payer⟩

def review (x : Case) (k : Key) (b : Incident) (t d : Moment) :=
  let u := b.established
  if b.contract==x.folder.sale.id && k==x.price && b.liable==x.folder.sale.buyer &&
    b.failed && u.through t && t.through d && x.folder.payment.transferred.earlier u &&
    supports x u d && expired x u &&
    (priceLeft x u d).any (fun z => z.2 && decide (0<z.1)) then some (held x b)
  else none

theorem review_iff (x k b t d a) : review x k b t d=some a ↔
    b.contract=x.folder.sale.id ∧ k=x.price ∧ b.liable=x.folder.sale.buyer ∧
    b.failed=true ∧ b.established.through t=true ∧ t.through d=true ∧
    x.folder.payment.transferred.earlier b.established=true ∧
    Paper.ruling x.folder b.established d=some .earnest ∧ expired x b.established=true ∧
    (∃ n, priceLeft x b.established d=some (n,true) ∧ 0<n) ∧ a=held x b := by
  rw [←supports_iff]
  cases q : priceLeft x b.established d with
  | none => simp [review,q,Option.any]
  | some z =>
    cases z
    simp [review,q,Option.any,and_assoc]
    intros; exact eq_comm

theorem consistent {x k b t d a} (h : review x k b t d=some a) :
    unpaid x k b d=some a ↔ x.folder.sale.due.earlier b.established=true := by
  obtain ⟨m,w,g,f,_,_,e,p,_,n,rfl⟩ := (review_iff ..).mp h
  rw [unpaid_iff]
  constructor
  · intro z; exact z.2.2.2.1.2.2.1
  · intro due
    have serious : Right.Serious x.folder b b.established :=
      ⟨m,f,due,by simp [Moment.through,e],by simp [Moment.through]⟩
    exact ⟨w,g,n,serious,p,.giver,g,by simp [held,tender,g,Right.other,splitCash]⟩

theorem budget {x k b t d a} (h : review x k b t d=some a) :
    0<a.components.retained ∧ a.components.retained=x.folder.payment.sum ∧
    a.components.retained+a.extra=max x.folder.payment.sum b.damages ∧
    ∃ n, 0<n ∧ n+a.components.retained=x.offer.price := by
  obtain ⟨_,_,_,_,_,_,_,p,_,⟨n,r,z⟩,rfl⟩ := (review_iff ..).mp h
  have f : 0<tender x b.established := ((Paper.earnest ..).mp p).2.1
  obtain ⟨_,_,_,_,_,_,u⟩ := (Earnest.paid _ _ _ _ f).mp rfl
  exact ⟨f,u.symm,by simp only [held,u];omega,n,z,(debt r).1⟩
end Dogma.Earnest.Bargain.Clock
