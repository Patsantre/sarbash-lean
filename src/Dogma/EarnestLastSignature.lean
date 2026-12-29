import Dogma.EarnestPreliminaryTests


set_option autoImplicit false
namespace Dogma.Earnest.Preliminary
def signs (x : Record) (m : SaleFile) (t : Moment) (p : Person) :=
  m.signs.any fun a => a.who==p && a.terms==x.promise.plan.sale && a.empowered &&
    x.promise.start.earlier a.made && a.made.through m.concluded &&
    a.made.through a.available && a.available.through t
def Written (x : Record) (m : SaleFile) (t : Moment) (p : Person) :=
  ∃ a ∈ m.signs,a.who=p ∧ a.terms=x.promise.plan.sale ∧ a.empowered=true ∧
    x.promise.start.earlier a.made=true ∧ a.made.through m.concluded=true ∧
    a.made.through a.available=true ∧ a.available.through t=true
def concluded (x : Record) (e : Item Delivery) (m : SaleFile) (t : Moment) :=
  let p := x.promise.plan
  m.reference==p.id && m.valid==.yes && m.concluded.through p.last && m.concluded.through t &&
    e.time.earlier m.concluded && signs x m t p.sale.buyer && signs x m t p.sale.seller

theorem written (x e m t) : concluded x e m t=true ↔
    m.reference=x.promise.plan.id ∧ m.valid=.yes ∧ m.concluded.through x.promise.plan.last=true ∧
    m.concluded.through t=true ∧ e.time.earlier m.concluded=true ∧
    Written x m t x.promise.plan.sale.buyer ∧ Written x m t x.promise.plan.sale.seller := by
  simp [concluded,signs,Written,List.any_eq_true,and_assoc]

def upon (x : Record) (e : Item Delivery) (m : SaleFile) (t : Moment) (u : Addition) :=
  if (placed x .special e t).isSome && concluded x e m t then some (settle x.clause u) else none

theorem upon_iff (x e m t u z) : upon x e m t u=some z ↔
    agreed x.promise t=true ∧ binds x t=true ∧ x.lawAllows=some true ∧
    paid x e t=true ∧ concluded x e m t=true ∧ settle x.clause u=z := by
  have a : (placed x .special e t).isSome=true ↔
      agreed x.promise t=true ∧ binds x t=true ∧ x.lawAllows=some true ∧ paid x e t=true := by
    cases h : placed x .special e t with
    | none => simpa [h] using (functions x .special e t ⟨0,some x.promise.plan.id,true,true⟩)
    | some s =>
      obtain ⟨q,b,_,l,p,_⟩ := (functions ..).mp h
      exact iff_of_true rfl ⟨q,b,l,p⟩
  simp [upon,a,and_assoc]

theorem included {x e m t u z} (h : success x e m t u=some z) :
    upon x e m t u=some z := by
  obtain ⟨i,b,l,p,f,a⟩ := (success_iff ..).mp h
  obtain ⟨k,v,r,q,y,w⟩ := (both ..).mp f
  have g := ((binds_iff ..).mp b).2.1
  have n := ((paid_iff ..).mp p).2.2.2.2.2.2.1
  have one (s) (o : Vote x e m t s) :
      e.time.earlier m.concluded=true ∧ Written x m t s := by
    obtain ⟨u,j,d,t1,e1,b1,k1,a1,g1⟩ := o
    simp only [Moment.before_iff,Moment.through_iff] at g n b1 k1
    exact ⟨by rw [Moment.before_iff];omega,
      u,j,d,t1,e1,by rw [Moment.before_iff];omega,by rw [Moment.through_iff];omega,a1,g1⟩
  exact (upon_iff ..).mpr ⟨i,b,l,p,(written ..).mpr
    ⟨k,v,r,q,(one _ y).1,(one _ y).2,(one _ w).2⟩,a⟩

namespace Trial
set_option maxRecDepth 16000
set_option maxHeartbeats 5500000
def signing (u : Moment) :=
  {mainFile with signs:=[{vote 1 with made:=u,available:=u},vote 2]}
def receipt := {cash with time:=⟨3,1⟩}
def betweenSale := signing ⟨2,3⟩
def use (m : SaleFile) (e := receipt) := upon x e m t .useAsPayment
theorem between :
    success x receipt betweenSale t .useAsPayment=none ∧
    use betweenSale=some ⟨10,0,0,90⟩ ∧ use mainFile=use betweenSale ∧
    use betweenSale {receipt with time:=⟨5,2⟩}=none ∧
    use (signing ⟨1,0⟩)=none ∧ use {betweenSale with valid:=.unknown}=none ∧
    use {betweenSale with concluded:=⟨5,1⟩}=none := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Earnest.Preliminary
