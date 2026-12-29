import Dogma.EarnestFunding



set_option autoImplicit false
namespace Dogma.Earnest.Preliminary
structure SaleFile where
  reference : Key
  signs : List Bargain.Signature
  concluded : Moment
  valid : Dogma.Evidence

def voted (x : Record) (e : Item Delivery) (m : SaleFile) (t : Moment) (p : Person) :=
  m.signs.any fun a => a.who==p && a.terms==x.promise.plan.sale && a.empowered &&
    e.time.earlier a.made && a.made.through m.concluded && a.made.through a.available && a.available.through t
def Vote (x : Record) (e : Item Delivery) (m : SaleFile) (t : Moment) (p : Person) :=
  ∃ a ∈ m.signs,a.who=p ∧ a.terms=x.promise.plan.sale ∧ a.empowered=true ∧
    e.time.earlier a.made=true ∧ a.made.through m.concluded=true ∧
    a.made.through a.available=true ∧ a.available.through t=true
def fulfilled (x : Record) (e : Item Delivery) (m : SaleFile) (t : Moment) :=
  let p := x.promise.plan
  m.reference==p.id && m.valid==.yes && m.concluded.through p.last && m.concluded.through t &&
    voted x e m t p.sale.buyer && voted x e m t p.sale.seller

theorem both (x e m t) : fulfilled x e m t=true ↔
    m.reference=x.promise.plan.id ∧ m.valid=.yes ∧ m.concluded.through x.promise.plan.last=true ∧
    m.concluded.through t=true ∧ Vote x e m t x.promise.plan.sale.buyer ∧
    Vote x e m t x.promise.plan.sale.seller := by
  simp [fulfilled,voted,Vote,List.any_eq_true,and_assoc]

structure Result where
  used : Nat
  returnNow : Nat
  openPart : Nat
  balance : Nat
  deriving DecidableEq, Repr

def applies (c : Clause) :=
  c.payer==c.plan.sale.buyer && c.coin==c.plan.sale.currency
def settle (c : Clause) (u : Addition) : Result :=
  let w := c.plan.sale
  let z := c.amount
  let pending := Result.mk 0 0 z w.price
  match onSuccess u (applies c) c.ifSuccess with
  | some .giveBack => ⟨0,z,0,w.price⟩
  | some .towardPrice =>
    if applies c then ⟨min z w.price,0,z-w.price,w.price-z⟩ else pending
  | _ => pending

theorem once (c u) :
    let z := settle c u
    z.used+z.returnNow+z.openPart=c.amount ∧ z.used+z.balance=c.plan.sale.price ∧
      (0<z.used → applies c=true ∧ onSuccess u (applies c) c.ifSuccess=some .towardPrice) := by
  cases h : onSuccess u (applies c) c.ifSuccess with
  | none => simp [settle,h]
  | some i => cases i <;> cases p : applies c <;> simp [p] at h <;> simp [settle,h,p] <;> omega

def success (x : Record) (e : Item Delivery) (m : SaleFile) (t : Moment) (u : Addition) :=
  if (placed x .special e t).isSome && fulfilled x e m t then some (settle x.clause u) else none

theorem success_iff (x e m t u z) : success x e m t u=some z ↔
    agreed x.promise t=true ∧ binds x t=true ∧ x.lawAllows=some true ∧
    paid x e t=true ∧ fulfilled x e m t=true ∧ settle x.clause u=z := by
  have a : (placed x .special e t).isSome=true ↔
      agreed x.promise t=true ∧ binds x t=true ∧ x.lawAllows=some true ∧ paid x e t=true := by
    cases h : placed x .special e t with
    | none =>
      have q := functions x .special e t ⟨0,some x.promise.plan.id,true,true⟩
      simpa [h] using q
    | some s =>
      obtain ⟨q,b,_,l,p,_⟩ := (functions ..).mp h
      exact iff_of_true rfl ⟨q,b,l,p⟩
  simp [success,a,and_assoc]

theorem funds {x e m t u z} (h : success x e m t u=some z) :
    z.used+z.returnNow+z.openPart=e.what.units ∧
    z.used+z.balance=x.promise.plan.sale.price := by
  obtain ⟨_,b,_,p,_,rfl⟩ := (success_iff ..).mp h
  have a := once x.clause u
  have s := ((paid_iff ..).mp p).2.2.2.2.1
  have j := ((binds_iff ..).mp b).1
  exact ⟨a.1.trans s.symm,a.2.1.trans (by rw [j])⟩
end Dogma.Earnest.Preliminary
