import Dogma.EstatePlan
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Personal.Transfer.Inheritance.File
open Collateral Mortal.Pool Competition

theorem differentSides (b e v y xs) (h : report b e v=some (y,xs)) :
    Mortal.permits e.nature .creditor .singular=true ∧
    Mortal.permits e.nature .debtor .general=true ∧
    e.accepted.heir≠b.payment.primary.b.creditor ∧
    e.accepted.heir≠b.payment.i.surety := by
  have k := ((inspect_iff ..).mp (((reported ..).mp h).1)).2.1
  obtain ⟨_,_,_,_,p,q,_,_,a,d,_,_,_,x⟩ := (ready_iff ..).mp k
  exact ⟨x,by simpa [record,Mortal.permits,Mortal.strict,Mortal.nature] using And.intro p q,a,d⟩

theorem excluded (b : Case) (e : Data) (v : Rank.FreeRule) (last : Moment)
    (c : e.nature.creditor.personal=true ∨ e.nature.creditor.otherwise=true) :
    report b e v=none ∧
    Mortal.surety (original b e) e.accepted b.cut e.known true false false
      (cap b) b.payment.paid.attributed (amount b e)=none ∧ pool b e last=none := by
  have forbids : Mortal.permits e.nature .creditor .singular=false :=
    (Mortal.obstacle ..).mpr c
  have ban : Mortal.permits (original b e).shape .creditor .singular=false := forbids
  refine ⟨?_,?_,?_⟩
  · cases z : report b e v with
    | none => rfl
    | some a =>
      cases a
      rw [(differentSides _ _ _ _ _ z).1] at forbids
      contradiction
  · cases q : Mortal.enforce (original b e) e.accepted b.cut e.known true false false <;>
      simp [Mortal.surety,q,ban]
  · cases r : pool b e last with
    | none => rfl
    | some z =>
      obtain ⟨⟨y,k⟩,_⟩ := (pool_iff ..).mp r
      have t := ((inspect_iff ..).mp k).2.1
      have p : Mortal.permits e.nature .creditor .singular=true := t.2.2.2.2.2.2.2.2
      rw [p] at forbids
      contradiction

def Shares (b : Case) (e : Data) (x : Award) :=
  x.old≤b.payment.primary.b.units-b.payment.paid.attributed ∧
  x.fresh≤b.payment.paid.attributed ∧ amount b e≤x.fresh ∧
  x.old+x.fresh=min b.payment.primary.b.units (e.accepted.value-e.accepted.consumed)

theorem bound (b e y) (h : inspect b e=some y) :
    amount b e≤b.payment.paid.attributed ∧
    b.payment.paid.attributed≤b.payment.primary.b.units ∧
    amount b e≤e.accepted.value-e.accepted.consumed := by
  obtain ⟨_,k,z,t,_⟩ := (inspect_iff ..).mp h
  have r := k.2.2.2.2.2.2.2.1
  obtain ⟨a,c,_⟩ := bounds _ _ t
  rw [a] at c
  exact ⟨Nat.le_trans r (Nat.min_le_left ..),by omega,Nat.le_trans r (Nat.min_le_right ..)⟩

theorem allShares (b e y xs) (h : report b e .openChoice=some (y,xs)) (x : Award) :
    x ∈ xs ↔ Shares b e x := by
  obtain ⟨ok,rfl⟩ := (reported ..).mp h
  obtain ⟨_,c,m⟩ := bound _ _ _ ok
  rw [possiblePlan,Rank.open_iff]
  simp only [balance,Competition.capacity,Shares,Nat.sub_add_cancel c,Nat.sub_add_cancel m]
  omega

theorem existsShare (b e y xs) (h : report b e .openChoice=some (y,xs)) :
    ∃ x ∈ xs, Shares b e x := by
  obtain ⟨a,c,m⟩ := bound _ _ _ ((reported ..).mp h).1
  let pool := min b.payment.primary.b.units (e.accepted.value-e.accepted.consumed)
  let recover := min pool b.payment.paid.attributed
  let x := Award.mk (pool-recover) recover
  have post : Shares b e x := by
    simp only [Shares,x,recover,pool]
    omega
  exact ⟨x,(allShares _ _ _ _ h x).mpr post,post⟩

end Dogma.Personal.Transfer.Inheritance.File
