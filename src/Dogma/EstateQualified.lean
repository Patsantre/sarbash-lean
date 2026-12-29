import Dogma.EstatePaidFirst
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Personal.Transfer.Inheritance.File
open Collateral Mortal.Pool

theorem natureOf (b z) (h : titleOf b=some z) :
    b.payment.primary.char=.ordinary := by
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,_,_,c,_⟩,_⟩ := (Papers.convey_iff ..).mp h
  exact c

theorem bothChecks (b e last z) (ok : pool b e last=some z) :
    b.payment.primary.char=.ordinary ∧
    Mortal.permits e.nature .creditor .singular=true ∧
    Mortal.permits e.nature .debtor .general=true ∧
    check (original b e) e.accepted b.cut e.known true false false
      (support b last) (rows b e)=some z ∧
    z.came=inherited b e ∧ z.aid=b.payment.paid.attributed ∧ z.back=amount b e ∧
    z.unpaid=b.payment.paid.attributed-amount b e := by
  obtain ⟨⟨y,h⟩,a,rfl⟩ := (pool_iff ..).mp ok
  obtain ⟨_,_,t,law,_⟩ := (inspect_iff ..).mp h
  obtain ⟨p,q,_⟩ := differentSides _ _ .openChoice y _
    ((reported ..).mpr ⟨h,rfl⟩)
  simp only [pool,h,Option.bind,if_pos a] at ok
  exact ⟨natureOf _ _ law,p,q,ok,rfl,rfl,rfl,rfl⟩

theorem reports (b e last v z) : pool b e last=some z ↔
    AfterAcceptance b e last ∧ z=balance b e ∧
    ∃ y, report b e v=some (y,plans v z) := by
  rw [pool_iff]
  constructor
  · rintro ⟨⟨y,h⟩,a,rfl⟩
    exact ⟨a,rfl,y,(reported ..).mpr ⟨h,rfl⟩⟩
  rintro ⟨a,k,y,h⟩
  exact ⟨⟨y,((reported ..).mp h).1⟩,a,k⟩

theorem special (b : Case) (e : Data) (last v)
    (p : b.payment.primary.char≠.ordinary) :
    titleOf b=none ∧ pool b e last=none ∧ report b e v=none ∧ firstTransfer b e=none := by
  have no : titleOf b=none := by
    cases h : titleOf b with
    | none => rfl
    | some z => exact False.elim (p (natureOf _ _ h))
  have k : inspect b e=none := by
    cases h : inspect b e with
    | none => rfl
    | some y =>
      obtain ⟨_,_,_,a,_⟩ := (inspect_iff ..).mp h
      rw [no] at a
      contradiction
  simp [pool,k,report,no,firstTransfer]



def primary (f : Mortal.Case) (a : Mortal.Assent) (c s : Moment) (xs : List (Item Delivery)) :=
  if f.role=.debtor then Mortal.balanceOf f a c s true false false xs else none

theorem primary_iff (f a c s xs u) :
    primary f a c s xs=some u ↔
      f.role=.debtor ∧ ∃ b, Mortal.acquire f a c s true=some b ∧ b.debtor≠b.creditor ∧
        Trace.Admissible (f.receipts++xs) ∧
        (∀ e ∈ xs, Qualifies b e ∧ a.date.through e.time=true ∧ e.time.through c=true) ∧
        ∃ n, Received b c xs n ∧
        (b.units-n,min b.units (a.value-a.consumed)-n,n-min b.units (a.value-a.consumed))=u := by
  by_cases h : f.role=.debtor
  · simp only [primary,h,if_true,true_and,Mortal.amount,Mortal.recovery]
    constructor
    · rintro ⟨b,k,⟨pass,diff,l⟩,valid,paid,res⟩
      simp at l
      subst k
      exact ⟨b,pass,diff,valid,paid,res⟩
    rintro ⟨b,pass,diff,valid,paid,res⟩
    exact ⟨b,_,⟨pass,diff,Or.inl rfl⟩,valid,paid,res⟩
  simp [primary,h]

theorem sameDebt (f : Mortal.Case) (a c s xs) (k : Mortal.Link) (h : f.role=.debtor) :
    primary {f with shape:={f.shape with creditor:=k}} a c s xs=primary f a c s xs := by
  cases f
  simp only at h
  subst_vars
  rfl

end Dogma.Personal.Transfer.Inheritance.File
