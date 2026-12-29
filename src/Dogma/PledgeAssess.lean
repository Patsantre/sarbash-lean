import Dogma.PledgeObjection
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense

def Estimate (out : Outcome) :=
  (∃ rows, out=.quoted rows) ∨ (∃ q, out=.alternatives q)

theorem live (w l i r v s xs z out)
    (ok : assess w l i r v s xs=some (z,out)) (h : Estimate out) :
    ∃ u, z.claim=some u ∧ next w l i xs z.account.outstanding u.qty=out := by
  obtain ⟨_,rfl⟩ := (verified ..).mp ok
  by_cases empty : z.account.outstanding=0
  · simp [applyTo,empty,Estimate] at h
  cases a : z.why with
  | some e => simp [applyTo,empty,a,Estimate] at h
  | none =>
    cases b : z.beforeRefusal with
    | none => simp [applyTo,empty,a,b,Estimate] at h
    | some u => exact ⟨u,by simp [View.claim,a,b],by simp [applyTo,empty,a,b]⟩

theorem quote_iff (w l i xs b n rows) :
    next w l i xs b n=.quoted rows ↔
      xs.prior=[] ∧ xs.later=[] ∧ n=Inheritance.cap i.file ∧ basis w l i=some rows := by
  cases h : basis w l i with
  | none => simp [next,h]
  | some a =>
    simp only [next,h,Option.some.injEq]
    split
    · rename_i j; simp [j.1,j.2.1,j.2.2]
    rename_i j
    have bad : ¬(xs.prior=[] ∧ xs.later=[] ∧ n=Inheritance.cap i.file ∧ a=rows) :=
      fun k => j ⟨k.1,k.2.1,k.2.2.1⟩
    split <;> simp only [bad] <;> simp

theorem both (w l i r v s xs z rows)
    (ok : assess w l i r v s xs=some (z,.quoted rows)) :
    xs=⟨[],[]⟩ ∧ z.why=none ∧ Active .continuous (underlying i) ∧ rows≠[] ∧
    ∃ u, z.claim=some u ∧ u.qty=Inheritance.cap i.file ∧
      ∀ a b, (a,b) ∈ rows ↔
        a ∈ Damage.compare w l (underlying i) .allClaims ∧
        b ∈ Damage.compare w l (underlying i) .securedOnly ∧
        a.before.interest=b.before.interest ∧ a.after.interest=b.after.interest := by
  obtain ⟨u,h,n⟩ := live _ _ _ _ _ _ _ _ _ ok (Or.inl ⟨_,rfl⟩)
  obtain ⟨f,g,e,t⟩ := (quote_iff ..).mp n
  obtain ⟨valid,rfl,existsRow⟩ := (priced ..).mp t
  have no := (payable _ _ _ _ _ _ _ ((verified ..).mp ok).1 _ h).2.2.2.1
  exact ⟨by cases xs; simp only at f g; rw [f,g], no,valid,existsRow,u,h,e,readings_iff _ _ _⟩

theorem each (w l i r v s xs z rows a b)
    (ok : assess w l i r v s xs=some (z,.quoted rows)) (mem : (a,b) ∈ rows) :
    ∃ u, z.claim=some u ∧ a.payable+a.reduction=u.qty ∧
      b.payable+b.reduction=u.qty ∧ u.qty≤z.account.outstanding := by
  obtain ⟨_,_,_,_,u,h,q,sh⟩ := both _ _ _ _ _ _ _ _ _ ok
  obtain ⟨k,m,_⟩ := (sh a b).mp mem
  exact ⟨u,h,(Damage.limit _ _ _ _ _ k).1.trans q.symm,
    (Damage.limit _ _ _ _ _ m).1.trans q.symm,
    (payable _ _ _ _ _ _ _ ((verified ..).mp ok).1 _ h).2.1⟩

theorem revised (w l i r v s xs z p)
    (ok : assess w l i r v s xs=some (z,.alternatives p)) :
    afterLoss i xs ∧ z.why=none ∧
    ∃ rows u, basis w l i=some rows ∧ z.claim=some u ∧
      p=quotations i l z.account.outstanding u.qty ∧
      p.atLoss≤u.qty ∧ p.atCall≤u.qty ∧ u.qty≤z.account.outstanding := by
  obtain ⟨u,h,n⟩ := live _ _ _ _ _ _ _ _ _ ok (Or.inr ⟨_,rfl⟩)
  obtain ⟨_,b,_,no,_⟩ := payable _ _ _ _ _ _ _ ((verified ..).mp ok).1 _ h
  unfold next at n
  cases k : basis w l i with
  | none => rw [k] at n; contradiction
  | some rows =>
    simp only [k] at n
    split at n
    · contradiction
    split at n
    · rename_i a
      cases n
      have c := ceilings i l z.account.outstanding u.qty
      exact ⟨a,no,rows,u,rfl,h,rfl,c.1,c.2.1,b⟩
    contradiction

end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
