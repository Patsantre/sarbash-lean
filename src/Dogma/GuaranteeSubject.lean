import Dogma.GuaranteeAssignee
import Dogma.GuaranteeSettle
set_option autoImplicit false
set_option maxHeartbeats 2900000

namespace Dogma.Guarantee.Unified
open Guarantee.Call Guarantee.Review Guarantee.Ledger

theorem sameCurrency (x f e t z) (h : withInspection x f e t=some z) :
    ∃ c, x.base.object=.money c ∧ f.subject=.money c ∧ e.what.asset=.money c ∧
      z.2.2=e.what.units := by
  obtain ⟨_,⟨r,c,u⟩,rfl⟩ := (inspection_iff ..).mp h
  obtain ⟨_,_,_,_,k,_,_,_,_,_,_,_,v,_⟩ := r
  exact ⟨c,u,k.trans u,v.trans u,rfl⟩



inductive Internal where
  | amount (currency : Key) (sum : Nat)
  | inKind (item : Asset) (units : Nat)
  | excluded
  | adaptation
  deriving DecidableEq

structure DeliveryBook where
  subject : Asset
  received : Nat
  limitLeft : Nat
  claimLeft : Nat
  settlement : Internal
  deriving DecidableEq

def covered (l : Recourse.Allocation) (sameKind : Bool) (a : Asset) (n : Nat) :=
  if Recourse.credit l .statutory 0 then
    match a with
    | .money k => Internal.amount k n
    | b => if sameKind then .inKind b n else .adaptation
  else .excluded

theorem moneyOnly (l u a n k y) :
    covered l u a n=.amount k y ↔ l≠.insurance ∧ a=.money k ∧ n=y := by
  cases l <;> cases a <;> cases u <;> simp [covered,Recourse.credit]

theorem kindOnly (l u a n b y) :
    covered l u a n=.inKind b y ↔ l≠.insurance ∧ u=true ∧ monetary a=false ∧ a=b ∧ n=y := by
  cases l <;> cases a <;> cases u <;> simp [covered,Recourse.credit,monetary]

def summary (x : Inquiry) (f : Request) (e : Item Payment) (t : Moment) (m : Aspect → Bool)
    (l : Recourse.Allocation) (u : Bool) : Option DeliveryBook :=
  if fullFile x f && external x f e t &&
    Settlement.ordinary (Settlement.collect x) f m then
    (Register.discharge x.base x.terms x.payable f [] t [e]).map fun z =>
      ⟨e.what.asset,e.what.units,z.remainingLimit,z.onDemand,covered l u e.what.asset e.what.units⟩
  else none

theorem summary_iff (x f e t m l u z) :
    summary x f e t m l u=some z ↔
    fullFile x f=true ∧ External x f e t ∧
    (∀ a ∈ Settlement.relevant, applies x.base.object f.subject a m=.ordinary) ∧
    z=⟨e.what.asset,e.what.units,x.payable-e.what.units,f.requested-e.what.units,
          covered l u e.what.asset e.what.units⟩ := by
  have j : Settlement.ordinary (Settlement.collect x) f m=true ↔
      ∀ a ∈ Settlement.relevant, applies x.base.object f.subject a m=.ordinary := by
    simp [Settlement.ordinary,Settlement.collect,List.all_eq_true]
  unfold summary
  split
  · next h =>
    simp only [Bool.and_eq_true,and_assoc,external_iff,j] at h
    rw [(inUnits _ _ _ _ h.2.1).1]
    rw [and_iff_right h.1,and_iff_right h.2.1,and_iff_right h.2.2]
    exact ⟨fun k => (Option.some.inj k).symm,fun k => congrArg some k.symm⟩
  · next h =>
    simp only [Bool.and_eq_true,and_assoc,external_iff,j] at h
    exact iff_of_false (by intro k;cases k) (fun k => h ⟨k.1,k.2.1,k.2.2.1⟩)

theorem monetary_case (x : Inquiry) (f e t m u c z) (g : x.base.object=.money c)
    (p : withInspection x f e t=some z) :
    summary x f e t m .silent u=some
      ⟨.money c,z.2.2,z.1,z.2.1,.amount c z.2.2⟩ := by
  obtain ⟨k,⟨j,_⟩,rfl⟩ := (inspection_iff ..).mp p
  have keep := j
  obtain ⟨_,_,_,_,l,_,_,_,_,_,_,_,h,_⟩ := j
  refine (summary_iff ..).mpr ⟨k,keep,fun a _ =>
    (compatible_iff ..).mpr ⟨l,.inl ⟨c,g⟩⟩,?_⟩
  rw [h,g]
  rfl
end Dogma.Guarantee.Unified
namespace Dogma.Guarantee.Settlement
open Guarantee.Call Guarantee.Review Guarantee.Ledger
def deliveries (p : File) (f : Request) (e : Item Payment) (t : Moment) (data : Feed)
    (m : Aspect → Bool) (l : Recourse.Allocation) (u : Bool) :=
  if transfer p f e t && issuedFor p f && decide (p.original.issued.day ≤ p.original.last) then
    (resolve data e.time.day p.original.quantity).bind fun n =>
      Unified.summary (view p n) f e t m l u
  else none

theorem statements (p f e t data m l u z) :
    deliveries p f e t data m l u=some z ↔
    transfer p f e t=true ∧ issuedFor p f=true ∧ p.original.issued.day≤p.original.last ∧
    ∃ n, resolve data e.time.day p.original.quantity=some n ∧
      Unified.summary (view p n) f e t m l u=some z := by
  unfold deliveries
  split
  · next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
    simp [Option.bind_eq_some,h.1,h.2.1,h.2.2]
  · next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
    exact iff_of_false (by intro k;cases k) (fun k => h ⟨k.1,k.2.1,k.2.2.1⟩)
end Dogma.Guarantee.Settlement
