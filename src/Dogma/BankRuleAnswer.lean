import Dogma.BankByKindPayment



set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Dogma.Guarantee.BankByKind.Case
open Guarantee.Call Guarantee.Review Guarantee.Ledger Guarantee.Settlement

def calculateDelivery (c : Case) (p : Item Payment) : Option Nat :=
  if c.mode (.aspect .writing)=.ordinary ∧ c.mode .paymentEnd=.ordinary ∧
    issuedFor c.file c.request=true ∧ c.file.original.issued.day ≤ c.file.original.last ∧
    p.time.day ≤ c.file.original.last then
    (resolve c.feed p.time.day c.file.original.quantity).bind fun n =>
      let iq := view c.file n
      if Unified.fullFile iq c.request && Unified.external iq c.request p c.cut then
        some (n-p.what.units)
      else none
  else none

def deliveryAnswer (c : Case) (p : Item Payment) :=
  (calculateDelivery c p).map (· == 0)

def Delivery (c : Case) (p : Item Payment) (n : Nat) : Prop :=
  c.Direct (.aspect .writing) ∧ c.Direct .paymentEnd ∧ c.Issued ∧
    p.time.day ≤ c.file.original.last ∧ Calculates c.feed p.time.day c.file.original.quantity n ∧
    Unified.fullFile (view c.file n) c.request=true ∧
    Unified.External (view c.file n) c.request p c.cut

theorem delivery_iff (c : Case) (p : Item Payment) (r : Nat) :
    calculateDelivery c p=some r ↔
      ∃ n, Delivery c p n ∧ n=p.what.units+r := by
  have eq : calculateDelivery c p=some r ↔
      ∃ n, Delivery c p n ∧ n-p.what.units=r := by
    have gate (a : Prop) [Decidable a] (x : Option Nat) :
        (if a then x else none)=some r ↔ a ∧ x=some r := by split <;> simp_all
    unfold calculateDelivery
    simp only [gate,Option.bind_eq_some,
      Bool.and_eq_true,Option.some.injEq,Unified.external_iff,issued_iff,direct_iff,
      calculates,Delivery,Issued]
    constructor
    · rintro ⟨⟨w,e,d,t,l⟩,n,h,⟨x,y⟩,u⟩
      exact ⟨n,⟨w,e,⟨t,d⟩,l,h,x,y⟩,u⟩
    · rintro ⟨n,⟨w,e,⟨t,d⟩,l,h,x,y⟩,u⟩
      exact ⟨⟨w,e,d,t,l⟩,n,h,⟨x,y⟩,u⟩
  rw [eq]
  apply exists_congr
  intro n
  apply and_congr_right
  intro h
  obtain ⟨_,_,_,_,_,cap,_,_,_,_,_,_,_,_,_,_,_,_,amt,_⟩ := h.2.2.2.2.2.2
  change c.request.requested ≤ n at cap
  omega

theorem delivered_iff (c : Case) (p : Item Payment) :
    c.deliveryAnswer p=some true ↔ c.Delivery p p.what.units := by
  have h : c.deliveryAnswer p=some true ↔ c.calculateDelivery p=some 0 := by
    cases e : c.calculateDelivery p <;> simp [deliveryAnswer,e]
  rw [h,delivery_iff]
  simp

theorem combined (c : Case) (p : Item Payment) :
    c.paidInFull p=some true ↔ c.deliveryAnswer p=some true ∧ c.Direct (.aspect .notification) := by
  rw [paid_iff,delivered_iff]
  constructor
  · rintro ⟨day,ok,issuance,q,file,external⟩
    have h := (projection c).mp ((suitable_iff ..).mpr ok)
    exact ⟨⟨h .writing (by decide),h .supply (by decide),issuance,day,q,file,external⟩,
      h .notification (by decide)⟩
  rintro ⟨⟨w,e,i,day,q,file,external⟩,z⟩
  refine ⟨day,(suitable_iff c).mp ((projection c).mpr ?_),i,q,file,external⟩
  intro k mem
  simp [relevant] at mem
  rcases mem with rfl|rfl|rfl <;> first | exact w | exact e | exact z

def second (c : Case) (v : Evidence) :=
  {c with source:=fun a => {c.source a with extraAddressee:=v}}

theorem unchanged (c : Case) (e : Item Payment) (v : Evidence) :
    (c.second v).calculateDelivery e=c.calculateDelivery e ∧
    (c.second v).deliveryAnswer e=c.deliveryAnswer e := by
  have w : (c.second v).mode (.aspect .writing)=c.mode (.aspect .writing) := by
    cases k : Unified.monetary c.asset <;>
      simp [mode,rules,Scheme.route,Scheme.needs,requires,properties,second,asset] at k ⊢ <;>
      simp [k]
  have u : (c.second v).mode .paymentEnd=c.mode .paymentEnd := by
    cases k : Unified.monetary c.asset <;>
      simp [mode,rules,Scheme.route,Scheme.needs,requires,properties,second,asset] at k ⊢ <;>
      simp [k]
  simp only [deliveryAnswer,calculateDelivery,w,u]
  exact ⟨rfl,rfl⟩
end Dogma.Guarantee.BankByKind.Case
