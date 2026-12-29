import Dogma.MeansProbe
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset

def initial (d : Facts) (s : Register.Ledger) : Bal :=
  ⟨Register.room s d.opposite,Register.room s d.principal,0,0⟩

def after (b : Bal) (n : Nat) : Bal :=
  ⟨b.left-n,b.counter-n,b.cash,b.net+n⟩

theorem change (b : Bal) (n : Nat) (pos : 0<n) : b ≠ after b n := by
  intro h
  have k := congrArg Bal.net h
  simp only [after] at k;omega

theorem requested (p : Rule) (d : Facts) (t : Moment) (s : Register.Ledger)
    (w : World) (n : Nat) (pos : 0<n) :
    n ≤ ceiling p d t s w ↔
    Hearing.verdict p.hearing (trial p d t n w) t = .yes ∧
    n ≤ (initial d s).left ∧ n ≤ (initial d s).counter := by
  rw [test p d t w n pos]
  unfold ceiling total initial
  dsimp only
  cases openAt p d t w <;> cases w.terms <;> cases targets d <;>
    simp <;> omega

theorem exactTrial (p : Rule) (d : Facts) (t : Moment) (s : Register.Ledger)
    (w : World) (n : Nat) (pos : 0<n) :
    n ≤ ceiling p d t s w ↔
    Hearing.applyLimit p.hearing (trial p d t n w) t (initial d s) =
      some (after (initial d s) n) := by
  rw [requested p d t s w n pos,Hearing.success _ _ _ _ _ (change _ _ pos)]
  apply and_congr_right
  intro _
  change _ ↔ Consumed _ _ n
  constructor
  · intro h;exact ⟨n,pos,Nat.le_refl n,by simp only [after];omega,by simp only [after];omega,
      rfl,rfl,Or.inl rfl⟩
  · rintro ⟨m,_,_,a,b,_,c,_⟩
    simp only [after] at a b c
    omega


theorem anyTrial (p : Rule) (d : Facts) (t : Moment) (s : Register.Ledger)
    (w : World) (n : Nat) (b : Bal)
    (step : Hearing.applyLimit p.hearing (trial p d t n w) t (initial d s) = some b) :
    b.net ≤ ceiling p d t s w ∧ b.cash=0 ∧
    b.left+b.net=Register.room s d.opposite ∧ b.counter+b.net=Register.room s d.principal := by
  by_cases h : initial d s=b
  · subst b;simp [initial]
  obtain ⟨k,r⟩ := (Hearing.success _ _ _ _ _ h).mp step
  change Consumed (initial d s) b n at r
  obtain ⟨m,pm,mn,a,c,e,f,_⟩ := r
  obtain ⟨o,y⟩ := (test p d t w n (by omega)).mp k
  simp only [initial,Nat.zero_add] at a c e f
  rw [f]
  refine ⟨?_,e,a,c⟩
  rw [requested p d t s w m pm,test p d t w m pm]
  exact ⟨⟨o,fun l j => Nat.le_trans mn (y l j)⟩,by simp only [initial];omega,
    by simp only [initial];omega⟩

theorem realizable (p : Rule) (d : Facts) (t : Moment) (s : Register.Ledger)
    (w : World) (z : Nat) (pos : 0<z) :
    z ≤ ceiling p d t s w ↔ ∃ n b,
      Hearing.applyLimit p.hearing (trial p d t n w) t (initial d s) = some b ∧ b.net=z := by
  constructor
  · intro h
    exact ⟨z,_,(exactTrial _ _ _ _ _ _ pos).mp h,by simp [after,initial]⟩
  · rintro ⟨n,b,k,rfl⟩
    exact (anyTrial _ _ _ _ _ _ _ k).1

theorem bounded (p : Rule) (d : Facts) (t : Moment) (s : Register.Ledger)
    (w : World) : ceiling p d t s w ≤ total d s := by
  unfold ceiling; split <;> (try split) <;> omega
end Dogma.Secondary.Means.Instant
