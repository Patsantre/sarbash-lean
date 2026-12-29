import Dogma.AssumedSuretySpending




set_option autoImplicit false
namespace Dogma.Assumption.Protection.Backup.Funding
open Obligations.Surety (received)



def supplements (c : Context) (rs : List Receipt) : List Receipt :=
  let b := c.file.security
  ⟨b.ref.debt,c.file.atTime.day,.principal,c.text.principalBefore,some b.id⟩ ::
    ⟨b.ref.debt,c.file.atTime.day,.interest,c.text.paidElsewhere,some b.id⟩ :: rs

def outlay (c : Context) (rs : List Receipt) :=
  received rs c.file.atTime.day (fun r => r.under = some c.text.contract.id)
def spent (c rs) := outlay c (supplements c rs)
def left (c : Context) (rs : List Receipt) :=
  c.text.contract.remainingLimit c.file.atTime.day (supplements c rs)

theorem contract (c rs n) (h : c.text.contract.totalPaymentLimit=some n) :
    left c rs=some (n-spent c rs) := by
  simp [left,Obligations.Surety.Terms.remainingLimit,h,spent,outlay]

theorem add (c rs) (h : c.text.contract.id=c.file.security.id) :
    spent c rs=c.text.principalBefore+c.text.paidElsewhere+outlay c rs := by
  let f := fun (n : Nat) (e : Receipt) =>
    if e.day ≤ c.file.atTime.day && decide (e.under = some c.text.contract.id)
    then n+e.amount else n
  have shift (ls : List Receipt) (n : Nat) : ls.foldl f n=n+ls.foldl f 0 := by
    induction ls generalizing n with
    | nil => simp
    | cons b bs ih =>
      simp only [List.foldl_cons]
      rw [ih,ih (f 0 b)]
      dsimp only [f]
      split <;> omega
  simp only [spent,outlay,supplements,received,List.foldl_cons]
  simpa [f,h] using shift rs (c.text.principalBefore+c.text.paidElsewhere)

def capital (c : Context) (rs : List Receipt) :=
  match c.text.kind with
  | .outstanding => none
  | .fixed => c.file.security.instrument.principalLimit.map
      (fun n => n-(c.text.principalBefore+outlay c rs))

def tighten (a : Option Nat) (b : Option Nat) :=
  match a,b with
  | some n,some k => some (min n k)
  | some 0,none => some 0
  | none,some k => some k
  | _,_ => none

theorem tightened (a b n) (h : tighten a b=some n) :
    (∀ k,a=some k → n≤k) ∧ (∀ k,b=some k → n≤k) ∧
    (a=some n ∨ b=some n) := by
  cases a with
  | none => cases b <;> simp [tighten] at h <;> simp [h]
  | some k =>
    cases b with
    | none => cases k <;> simp [tighten] at h <;> simp [←h]
    | some t => simp [tighten] at h; simp; omega

def amount (c rs) (a : Answer) :=
  tighten (left c rs) (tighten (capital c rs) a.maximum)

def assess (c : Context) : Option Answer := do
  guard (identified c)
  let a ← state c c.file
  let rs ← checked c
  return {a with maximum:=amount c rs a}

def Account (c : Context) (a : Answer) (rs : List Receipt) :=
  Identified c ∧ state c c.file=some a ∧ Entries c rs

theorem audit (c z) :
    assess c=some z ↔ ∃ a rs, Account c a rs ∧ {a with maximum:=amount c rs a}=z := by
  simp only [Account,←selected,←document]
  cases h : state c c.file <;> cases j : checked c <;> simp [assess,guard,h,j,and_assoc]

theorem reserved (c z n k) (ok : assess c=some z) (h : z.maximum=some n)
    (cap : c.text.contract.totalPaymentLimit=some k) :
    ∃ a rs,Account c a rs ∧
      n ≤ k-(c.text.principalBefore+c.text.paidElsewhere+outlay c rs) ∧
      (∀ m,a.maximum=some m → n≤m) := by
  obtain ⟨a,rs,b,rfl⟩ := (audit ..).mp ok
  have v := tightened _ _ _ (show amount c rs a=some n from h)
  have l := v.1 _ (contract c rs _ cap)
  rw [add _ _ b.1.2.1] at l
  refine ⟨a,rs,b,l,?_⟩
  intro m e
  have p : ∃ j,tighten (capital c rs) a.maximum=some j := by
    rw [e]
    cases capital c rs <;> simp [tighten]
  obtain ⟨j,f⟩ := p
  exact Nat.le_trans (v.2.1 _ f) ((tightened _ _ _ f).2.1 _ e)

theorem exhausted (c a rs k) (p : Account c a rs)
    (cap : c.text.contract.totalPaymentLimit=some k) (full : k≤spent c rs) :
    assess c=some {a with maximum:=some 0} := by
  apply (audit ..).mpr
  refine ⟨a,rs,p,?_⟩
  unfold amount
  rw [contract _ _ _ cap,Nat.sub_eq_zero_of_le full]
  cases tighten (capital c rs) a.maximum <;> simp [tighten]
end Dogma.Assumption.Protection.Backup.Funding
