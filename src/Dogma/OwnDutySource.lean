import Dogma.OwnDutyProof



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Inheritance.OwnDuty.SourceFile
open Promise Routes Routes.Choice Secondary Secondary.Means

def matchesDebt (f : Fund) :=
  {f.secured with units:=f.primary.b.units} == f.primary.b

def One (x y : Bond) :=
  x.key=y.key ∧ x.deal=y.deal ∧ x.source=y.source ∧ x.basis=y.basis ∧
  x.debtor=y.debtor ∧ x.creditor=y.creditor ∧ x.conduct=y.conduct ∧ x.object=y.object

theorem identity (f : Fund) :
    matchesDebt f=true ↔ One f.secured f.primary.b := by
  unfold matchesDebt
  rw [beq_iff_eq]
  generalize f.secured=x
  generalize f.primary.b=y
  cases x; cases y
  simp [One]

def beforeCash (b : Collateral.Case) (a : FileData) (t : Moment) (v : Reading)
    (e : Evidence) :=
  if matchesDebt b.payment then some (inspect b a t v e) else none

theorem issued (b a t v e xs) : beforeCash b a t v e=some (.ok xs) ↔
    One b.payment.secured b.payment.primary.b ∧ Consistent b a t v e xs := by
  cases h : matchesDebt b.payment <;> simp [beforeCash,←identity,h,inspect_iff]

theorem reject (b a t v e) : beforeCash b a t v e=none ↔
    ¬One b.payment.secured b.payment.primary.b := by
  cases h : matchesDebt b.payment <;> simp [beforeCash,←identity,h]

theorem outlay (b a t v e xs) :
    beforeCash b a t v e=some (.ok xs) →
    xs≠[] ∧ ∀ n, (Source.regular,some n) ∈ xs ↔
      e.allows false=true ∧ Conditions b a t ∧ 0<cap b ∧ n=cap b := by
  intro h
  have p := (inspect_iff ..).mpr ((issued ..).mp h).2
  exact ⟨notEmpty p,amount_iff p⟩

theorem mandate (b a t v e xs n)
    (h : beforeCash b a t v e=some (.ok xs)) (m : (Source.regular,some n) ∈ xs) :
    ∃ z, suit b a t=some z ∧ z.qty=n ∧ z.instrument≠z.principal ∧
      z.principal=b.payment.secured.key ∧ z.p=b.payment.i.surety ∧
      z.k=b.payment.secured.creditor ∧ z.asset=b.payment.secured.object := by
  obtain ⟨one,h'⟩ := (issued ..).mp h
  obtain ⟨z,s,g,d,q,c,x,_⟩ := identified ((inspect_iff ..).mpr h') n m
  obtain ⟨_,cond,_,rfl⟩ := (suit_iff ..).mp s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,_,_,cred,_⟩ := cond
  obtain ⟨key,_,_,_,_,who,_,obj⟩ := one
  exact ⟨_,s,g,d,key.symm,q,cred.symm.trans who.symm,o.symm.trans obj.symm⟩

theorem afterCash {b z} (h : Collateral.titleOf b=some z) :
    One b.payment.secured b.payment.primary.b := by
  unfold Collateral.titleOf Papers.convey at h
  split at h
  · unfold Transfer.result at h
    split at h
    · rename_i d
      exact (identity b.payment).mp ((Bool.and_eq_true ..).mp d).2
    · contradiction
  · contradiction

theorem compatible {b z} (h : Collateral.titleOf b=some z) (a t v e) :
    beforeCash b a t v e=some (inspect b a t v e) := by
  simp [beforeCash,(identity ..).mpr (afterCash h)]

theorem earlier (b a t v e m p) :
    beforeCash {b with payment:={b.payment with move:=m,paid:=p}} a t v e=
      beforeCash b a t v e := rfl
end Dogma.Personal.Transfer.Inheritance.OwnDuty.SourceFile
