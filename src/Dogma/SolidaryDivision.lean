import Dogma.SolidaryRecord



set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Plural.BurdenSeveral.Calibrated
open External External.Schedule ShareBack Fraction Insolvent
open LossFinding (Sources Division Distribution)
open Expense (duty names)
open Finding (Position recorded request result)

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



def claim (m r p t u s) (j : Person) := do
  let z ← divide m r p t u s
  let a := request r p t u
  let n := LossFinding.back a j * z.each.count
  if j ∈ names r ∧ j ≠ r.payer ∧ j ≠ p ∧
     LossFinding.prior a j * (names r).length ≤ (duty r).face ∧ n < z.each.total
  then some (Ratio.mk (z.each.total-n) z.each.count) else none

theorem claim_iff {m r p t u s z} (h : divide m r p t u s = some z) (j q) :
    claim m r p t u s j = some q ↔
    j ∈ names r ∧ j ≠ r.payer ∧ j ≠ p ∧
    LossFinding.prior (request r p t u) j * (names r).length ≤ (duty r).face ∧
    q.count = z.each.count ∧ 0 < q.total ∧
    q.total + LossFinding.back (request r p t u) j * z.each.count = z.each.total := by
  simp only [claim,h,bind,Option.bind,ite_some_none_eq_some]
  constructor
  · rintro ⟨⟨a,b,c,d,g⟩,rfl⟩
    exact ⟨a,b,c,d,rfl,Nat.sub_pos_of_lt g,Nat.sub_add_cancel (Nat.le_of_lt g)⟩
  · rintro ⟨a,b,c,d,i,j,k⟩
    refine ⟨⟨a,b,c,d,by omega⟩,?_⟩
    exact LossFinding.equalRatio (by simp; omega) (by simp; omega)

theorem guard (m r p t u s) (unit : r.x.c.scale=1) :
    divide m r p t u s =
      if secured r u s then Finding.divide m r p t u s.facts else none := by
  have ok : ready m r p t u s=true ↔ secured r u s=true ∧ Finding.ready m r p t u s.facts=true := by
    rw [ready_iff,secured_iff,Finding.ready_iff,oldData _ _ _ _ _ _ unit]
  unfold divide Finding.divide
  by_cases g : secured r u s=true <;> simp [ok,g]

theorem oldClaim (m r p t u s j) (unit : r.x.c.scale=1) (good : Secured r u s) :
    claim m r p t u s j=Finding.claim m r p t u s.facts j := by
  have eq := guard m r p t u s unit
  rw [if_pos ((secured_iff ..).mpr good)] at eq
  cases h : divide m r p t u s with
  | none =>
    have z := eq.symm.trans h
    simp [claim,h,Finding.claim,Finding.account,Finding.burden,z]
  | some z =>
    have q := eq.symm.trans h
    have iff (y) := (claim_iff h j y).trans (Finding.claim_iff q j y).symm
    cases a : claim m r p t u s j with
    | none =>
      cases b : Finding.claim m r p t u s.facts j with
      | none => rfl
      | some y => exact (by have := (iff y).mpr b; rw [a] at this; cases this)
    | some y => exact ((iff y).mp a).symm

theorem clash {r : Position} {e} (g : e ∈ r.internal)
    (collision : e.uid ∈ External.ids r.x) (m p t u s j) :
    divide m r p t u s=none ∧ burden m r p t u s j=none ∧ claim m r p t u s j=none := by
  have n : divide m r p t u s=none := by
    cases h : divide m r p t u s with
    | none => rfl
    | some z => exact ((noAlias ((divide_iff ..).mp h).1 g).1 collision).elim
  exact ⟨n,by simp [burden,n],by simp [claim,n]⟩

theorem all (m r p t u s j q) :
    claim m r p t u s j = some q ↔
    Grounds m r p t u s ∧ j ∈ names r ∧ j ≠ r.payer ∧ j ≠ p ∧
    LossFinding.prior (request r p t u) j * (names r).length ≤ (duty r).face ∧
    q.count=(names r).length-1 ∧ 0<q.total ∧
    q.total + receivedBack (origin r) u j * q.count + receivedBack (origin r) u p =
      (duty r).face := by
  by_cases h : Grounds m r p t u s
  · have div : divide m r p t u s = some (result (request r p t u)) :=
      (divide_iff ..).mpr ⟨h,numbers h⟩
    rw [claim_iff div,and_iff_right h]
    have x : LossFinding.back (request r p t u) j=receivedBack (origin r) u j :=
      sameReceipts h.basis p j u
    have y : LossFinding.returned (request r p t u)=receivedBack (origin r) u p :=
      sameReceipts h.basis p p u
    have l : receivedBack (origin r) u p ≤ (duty r).face := by
      have m := (numbers h).conservation
      rw [y] at m
      exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq m)
    rw [x]
    change _ ∧ _ ∧ _ ∧ _ ∧ q.count=(names r).length-1 ∧ 0<q.total ∧
      q.total + receivedBack (origin r) u j * ((names r).length-1) =
        (duty r).face - LossFinding.returned (request r p t u) ↔ _
    rw [y]
    constructor
    · rintro ⟨a,b,c,d,e,f,g⟩
      exact ⟨a,b,c,d,e,f,by rw [e,g,Nat.sub_add_cancel l]⟩
    · rintro ⟨a,b,c,d,e,f,g⟩
      rw [e] at g
      exact ⟨a,b,c,d,e,f,by omega⟩
  · have k : ready m r p t u s≠true := mt (ready_iff ..).mp h
    simp [h,claim,divide,k]

end Dogma.Plural.BurdenSeveral.Calibrated
