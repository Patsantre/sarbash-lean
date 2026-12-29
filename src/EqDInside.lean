import EqDOld
set_option autoImplicit false
namespace Compare.D
open Obligations Obligations.DebtAssumption Obligations.PluralObligation

theorem oldFigures (n x : Nat) (le : x ≤ n) :
    (booked n x).account.remaining = n-x ∧
    (booked n x).account.attributed 1 = x ∧
    (booked n x).account.attributed 0 = 0 ∧ (booked n x).excess = 0 := by
  simp [booked,startN,Account.post,Account.remaining,Account.received,Account.attributed,
    Account.creditable,Account.claimAmount,Account.start,Nat.min_eq_left le]

def taken (x r : Nat) : Inside Nat Nat Nat Nat :=
  ⟨acc x r, if x-r = 0 then none else some ⟨7,2,3,1,x-r,true,.ordinary⟩,duty 2 3 (x-r),none⟩

theorem oldInside (f : Dossier) (x r : Nat)
    (title : f.debt.claim.id = 7 ∧ f.debt.claim.debtor = 2 ∧
      f.debt.claim.item = 1 ∧ f.debt.claim.monetary = true ∧ f.debt.claim.character = .ordinary)
    (receiver : f.agreement.ref.incoming = 3)
    (calculated : f.internalAt cut cut = .ok (acc x r)) :
    f.inside cut cut (fun _ n => n) = .ok (taken x r) := by
  obtain ⟨key,deb,unit,money,kind⟩ := title
  simp [File.inside,calculated,acc,InternalBalance.remaining,InternalBalance.compensation,
    taken,receiver,key,deb,unit,money,kind,ClaimTransfer.Claim.duty,duty,
    pure,Except.pure,bind,Except.bind]
  split <;> simp_all [Money.paymentDuty]

theorem withTitle (n x : Nat) (pos : 0 < x) (le : x ≤ n) :
    (fileN n x).inside cut cut (fun _ n => n) = .ok (taken x 0) ∧
    ∀ r, r ≤ x → (fileN n x [repay r]).inside cut cut (fun _ n => n) = .ok (taken x r) := by
  have h := oldInternal n x pos le
  constructor
  · exact oldInside _ x 0 ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl h.1
  intro r bound
  exact oldInside _ x r ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl ((h.2 r).trans (if_pos bound))

end Compare.D
