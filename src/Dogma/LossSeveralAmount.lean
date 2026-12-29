import Dogma.LossSeveral
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.Plural.BurdenSeveral.Finding
open External.Schedule ShareBack
open LossFinding (Sources Division Distribution)
open Expense (duty names)


def result (a : LossFinding.Request) : LossFinding.Division :=
  let n := LossFinding.num a
  let f := LossFinding.face a
  let e := LossFinding.returned a
  ⟨⟨f-e*n,n⟩,⟨f-e*n,n*(n-1)⟩,⟨f-e,n-1⟩⟩

def divide (m r p t u s) :=
  if ready m r p t u s then some (result (request r p t u)) else none

theorem atLeast {m r p t u s} (h : Grounds m r p t u s) :
    2 ≤ LossFinding.num (request r p t u) := by
  have i := h.member
  have j := (Portions.joint h.basis.payer).2.1
  change 2 ≤ (names r).length
  cases e : names r with
  | nil => rw [e] at i; contradiction
  | cons x xs =>
    cases xs with
    | nil => rw [e] at i j; simp at i j; exact (h.other (i.trans j.symm)).elim
    | cons => simp

theorem numbers {m r p t u s} (h : Grounds m r p t u s) :
    Distribution (request r p t u) (result (request r p t u)) := by
  let a := request r p t u
  have n : 2 ≤ LossFinding.num a := atLeast h
  have k : LossFinding.returned a * LossFinding.num a < LossFinding.face a := h.short
  have l : LossFinding.returned a ≤ LossFinding.returned a * LossFinding.num a :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨rfl,Nat.sub_add_cancel (Nat.le_of_lt k),rfl,rfl,
    Nat.sub_add_cancel (show 1 ≤ LossFinding.num a by omega),Nat.sub_add_cancel (by
      exact Nat.le_trans l (Nat.le_of_lt k))⟩

theorem divide_iff (m r p t u s z) :
    divide m r p t u s = some z ↔ Grounds m r p t u s ∧ Distribution (request r p t u) z := by
  rw [divide,ite_some_none_eq_some,ready_iff]
  exact ⟨fun ⟨h,e⟩ => ⟨h,e ▸ numbers h⟩,
    fun ⟨h,k⟩ => ⟨h,LossFinding.determined (numbers h) k⟩⟩

def burden (m r p t u s) (j : Person) :=
  (divide m r p t u s).bind fun z => if j∈names r ∧ j≠p then some z.each else none

theorem burden_iff {m r p t u s z} (h : divide m r p t u s = some z) (j q) :
    burden m r p t u s j = some q ↔ j∈names r ∧ j≠p ∧ q=z.each := by
  simp [burden,h,ite_some_none_eq_some,and_assoc,eq_comm (a:=z.each)]

theorem shared {m r p t u s z} (h : divide m r p t u s = some z) :
    let a := request r p t u
    0 < z.loss.total ∧ z.loss.total + LossFinding.returned a * (names r).length = (duty r).face ∧
    z.each.count + 1 = (names r).length ∧ 0 < z.each.count ∧
    (duty r).face * z.each.count + z.increment.total = z.each.total * (names r).length ∧
    burden m r p t u s r.payer = some z.each ∧ burden m r p t u s p = none := by
  obtain ⟨b,c⟩ := (divide_iff ..).mp h
  have n : 2 ≤ (names r).length := atLeast b
  have e : z.each.count + 1 = (names r).length := c.remaining
  have strict := b.short
  have loss : z.loss.total + LossFinding.returned (request r p t u) * (names r).length =
      (duty r).face := c.missing
  have old : z.each.total + LossFinding.returned (request r p t u) = (duty r).face :=
    c.conservation
  refine ⟨by omega,loss,e,by omega,?_,(burden_iff h ..).mpr
    ⟨(Portions.joint b.basis.payer).2.1,Ne.symm b.other,rfl⟩,by simp [burden,h]⟩
  have a := congrArg (fun x => x * (names r).length) old
  dsimp only at a
  rw [Nat.add_mul] at a
  simp only [← e,Nat.mul_succ] at a loss
  simp only [c.spread,← e,Nat.mul_succ]
  omega

def account (m r p t u s) (j : Person) :=
  let a := request r p t u
  if j ≠ r.payer ∧ LossFinding.prior a j * (names r).length ≤ (duty r).face then
    (burden m r p t u s j).map fun w =>
      settle w.total (LossFinding.back a j * w.count)
  else none

def claim (m r p t u s) (j : Person) :=
  (account m r p t u s j).bind fun y =>
    if 0 < y.openAmount then some (Ratio.mk y.openAmount ((names r).length-1)) else none

theorem account_iff {m r p t u s z} (h : divide m r p t u s = some z) (j a) :
    account m r p t u s j = some a ↔
    j ∈ names r ∧ j ≠ r.payer ∧ j ≠ p ∧
    LossFinding.prior (request r p t u) j * (names r).length ≤ (duty r).face ∧
    Balances z.each.total (LossFinding.back (request r p t u) j * z.each.count) a := by
  simp only [account]
  split
  · next k =>
    simp only [Option.map_eq_some',burden_iff h,settle_iff]
    exact ⟨fun ⟨_,⟨i,l,e⟩,q⟩ => ⟨i,k.1,l,k.2,e ▸ q⟩,
      fun ⟨i,_,l,_,q⟩ => ⟨_,⟨i,l,rfl⟩,q⟩⟩
  next k => exact ⟨by intro e;contradiction,fun v => (k ⟨v.2.1,v.2.2.2.1⟩).elim⟩

theorem claim_iff {m r p t u s z} (h : divide m r p t u s = some z) (j q) :
    claim m r p t u s j = some q ↔
    j ∈ names r ∧ j ≠ r.payer ∧ j ≠ p ∧
    LossFinding.prior (request r p t u) j * (names r).length ≤ (duty r).face ∧
    q.count = z.each.count ∧ 0 < q.total ∧
    q.total + LossFinding.back (request r p t u) j * z.each.count = z.each.total := by
  have n := (shared h).2.2.1
  simp only [claim,Option.bind_eq_some,ite_some_none_eq_some,account_iff h]
  constructor
  · rintro ⟨a,⟨i,j,b,c,g⟩,k,rfl⟩
    obtain ⟨d,e,l⟩ := g
    simp only
    exact ⟨i,j,b,c,by omega,k,by omega⟩
  rintro ⟨i,l,g,k,v,a,b⟩
  exact ⟨⟨LossFinding.back (request r p t u) j * z.each.count,q.total,0⟩,
    ⟨i,l,g,k,(Nat.add_comm ..).trans b,rfl,Or.inr rfl⟩,a,
    LossFinding.equalRatio rfl (by simp; omega)⟩

theorem noSelf (m r p t u s) :
    claim m r p t u s r.payer = none ∧ claim m r p t u s p = none := by
  cases h : divide m r p t u s <;> simp [claim,account,burden,h]
end Dogma.Plural.BurdenSeveral.Finding
