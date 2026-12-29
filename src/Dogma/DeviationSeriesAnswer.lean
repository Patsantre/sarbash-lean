import Dogma.DeviationSeriesSale



set_option autoImplicit false
namespace Dogma.Exchange.DeviationPrice.Series
open DeviationBasis

structure Answer where
  left : Nat
  link : Option Bool
  status : Option Status
  suspension : Option Batch.Position
  abandonment : Option Batch.Position
  price : Option Batch.Answer
  supply : Option Batch.Answer
  deriving DecidableEq, Repr

def reply (d : File) (h : Story) (x : Harm) (e : Item Exit) (price units : Nat)
    (v : Version) : Option Answer := do
  let n ← payable h x e
  let u := holdNotice e x
  return ⟨n,attached d h v u,reaction d h v u,
    limit d h v x .suspend,limit d h v x .abandon,
    hearing d h v (obligation h x) (fullStay h e) price,buyer d h v x units⟩

def review (d : File) (h : Story) (x : Harm) (e : Item Exit) (price units : Nat) :=
  run d h.point (reply d h x e price units)

def OnFile (d : File) (h : Story) (x : Harm) (e : Item Exit) (p n : Nat)
    (v : Version) (a : Answer) :=
  (h.point,v) ∈ d.versions ∧ Supported h x e a.left ∧
  attached d h v (holdNotice e x)=a.link ∧ reaction d h v (holdNotice e x)=a.status ∧
  limit d h v x .suspend=a.suspension ∧ limit d h v x .abandon=a.abandonment ∧
  hearing d h v (obligation h x) (fullStay h e) p=a.price ∧ buyer d h v x n=a.supply

theorem review_iff (d h x e p n v a) :
    (v,some a) ∈ review d h x e p n ↔ OnFile d h x e p n v a := by
  cases a
  simp only [review,run_iff,reply,bind,Option.bind_eq_some,pure,Option.some.injEq,
    OnFile,Answer.mk.injEq,←payable_iff]
  simp
  intro _
  constructor
  · rintro ⟨_,w,rfl,u⟩
    exact ⟨w,u⟩
  · rintro ⟨w,u⟩
    exact ⟨_,w,rfl,u⟩

theorem single (d h x e p n v a b)
    (m : (v,some a) ∈ review d h x e p n)
    (j : (v,some b) ∈ review d h x e p n) : a=b := by
  rw [review,run_iff] at m j
  exact Option.some.inj (m.2.symm.trans j.2)

theorem actual (d h x e p n v a) (m : (v,some a) ∈ review d h x e p n) :
    a.left + x.received=x.amount ∧
    (a.link=some true ↔ Cites d h v (holdNotice e x)) ∧
    (∀ r, a.suspension=some r ↔ Limit d h v x .suspend r) ∧
    (∀ r, a.abandonment=some r ↔ Limit d h v x .abandon r) ∧
    (a.price=some .pass ↔ Right d h v (obligation h x) (fullStay h e) p) ∧
    (a.supply=some .pass ↔ CanAsk d h v x n) := by
  obtain ⟨_,k,l,_,u,w,c,y⟩ := (review_iff ..).mp m
  rw [←l,←u,←w,←c,←y]
  exact ⟨k.2.2,attached_iff ..,fun _ => limit_iff ..,fun _ => limit_iff ..,hearing_iff ..,buyer_iff ..⟩

theorem before (d h x e p n v a) (m : (v,some a) ∈ review d h x e p n)
    (j : Nat) (old : debt h (holdNotice e x)=some j) :
    (v,Result.response a.status (some a.left) a.link,a.price) ∈ lossCase d h e x p := by
  obtain ⟨i,t,l,z,_,_,k,_⟩ := (review_iff ..).mp m
  have pay := (payable_iff ..).mpr t
  simp only [payable,(verified_iff ..).mpr t.1,if_true] at pay
  have eq : j=a.left := Option.some.inj ((((debt_iff ..).mp old).2.2).symm.trans pay)
  subst j
  exact (lossCase_iff ..).mpr ⟨i,z,(debt_iff ..).mp old,(oldLink d h v _ _ old).symm.trans l,k⟩

theorem sameTotals (d h x e p n v a) (m : (v,some a) ∈ review d h x e p n) (s : Moment) :
    volume h.order.lot s (saleRows h x).xs=volume h.order.lot s h.xs ∧
    volume h.order.cash s (saleRows h x).xs=volume h.order.cash s h.xs :=
  conserved h x e ((review_iff ..).mp m).2.1.1 s

end Dogma.Exchange.DeviationPrice.Series
