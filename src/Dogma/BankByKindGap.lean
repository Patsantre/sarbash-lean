import Dogma.BankByKindTests



set_option autoImplicit false
namespace Dogma.Guarantee.BankByKind
open Guarantee.Call Guarantee.Review Guarantee.Ledger Guarantee.Settlement
open Guarantee.Unified (DeliveryBook)

theorem gap {c : Case} {e : Item Payment} {z : DeliveryBook} (h : c.book e=some z) :
    ∃ n, c.Facts e n ∧ z.limitLeft=z.claimLeft+(n-c.request.requested) ∧
      (z.limitLeft=0 ↔ z.claimLeft=0 ∧ n=c.request.requested) ∧
      (z.claimLeft=0 ↔ e.what.units=c.request.requested) := by
  obtain ⟨n,f,k⟩ := (Case.book_iff ..).mp h
  have a := (Case.linked f).2.2.2
  obtain ⟨_,r,p,q,_⟩ := k
  exact ⟨n,f,by omega,by omega,by omega⟩

theorem paidSeparate {c : Case} {e : Item Payment} {z : DeliveryBook} (h : c.book e=some z)
    (day : e.time.day ≤ c.file.original.last)
    (left : 0 < z.limitLeft) : c.paidInFull e=some false := by
  obtain ⟨_,p,_⟩ := gap h
  have ready := (Case.suitable_iff ..).mpr p.1
  have direct : c.mode .paymentEnd=.ordinary :=
    (Case.direct_iff ..).mpr ((Case.ready_iff ..).mp ready (.aspect .supply) (by decide))
  simp [Case.paidInFull,direct,day,h,Nat.ne_of_gt left,End.reason]

namespace Tests
set_option maxHeartbeats 3200000
def reserve (cap : Nat) := sample bonds 80 (.fixed cap)

theorem oneMore :
    (reserve 79).book (payment bonds 80)=none ∧
    (reserve 80).book (payment bonds 80)=some ⟨bonds,80,0,0,.adaptation⟩ ∧
    (reserve 80).paidInFull (payment bonds 80)=some true ∧
    (reserve 81).book (payment bonds 80)=some ⟨bonds,80,1,0,.adaptation⟩ ∧
    (reserve 81).paidInFull (payment bonds 80)=some false ∧
    (reserve 81).book (payment (.bonds 5) 80)=none ∧
    (reserve 81).book (payment (.shares 4) 80)=none := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Guarantee.BankByKind
