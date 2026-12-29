import Dogma.UnityRegister
set_option autoImplicit false
namespace Dogma.Unity.Register
open Cession



def atTransfer (r : Right) (m : Move) (ps : List (Item Delivery)) :=
  {r with b:={r.b with units:=(balance r.b m.date ps).openAmount}}

def docket (r : Right) (e : Event) (t : Moment) (ps : List (Item Delivery)) (permit : Bool) :=
  if Trace.ordered ps && ps.all (fun p =>
      p.uid != e.move.id && p.time.earlier e.move.date && r.b.direct p)
  then change (atTransfer r e.move ps) e t permit else none

theorem title (r e t ps a s) :
    docket r e t ps a = some s ↔ Trace.Admissible ps ∧
    (∀ p ∈ ps, p.uid≠e.move.id ∧ p.time.earlier e.move.date=true ∧ Qualifies r.b p) ∧
    Change (atTransfer r e.move ps) e t a s := by
  unfold docket
  split <;> rename_i k <;>
    simp only [Bool.and_eq_true,Trace.ordered_iff,List.all_eq_true,bne_iff_ne,
      direct_iff,and_assoc] at k
  · rw [change_iff];exact ⟨fun h => ⟨k.1,k.2,h⟩,fun h => h.2.2⟩
  · exact ⟨(fun h => by cases h),fun h => False.elim (k ⟨h.1,h.2.1⟩)⟩

theorem entire (r e t ps a s v) (h : docket r e t ps a = some s) :
    (balance r.b e.move.date ps).credited + (pieces s v).closed +
      (pieces s v).openSum = r.b.units := by
  have u := (conservation _ _ _ _ _ v ((title ..).mp h).2.2).1
  have d := (settle_iff r.b.units (volume r.b e.move.date ps) _).mp rfl
  rw [Nat.add_assoc,u]
  exact d.1

namespace File
def group (join fund : Bool) : Group :=
  let others := if fund then [6] else []
  if join then ⟨2::others,3⟩ else ⟨3::2::others,9⟩

def entry (join fund recorded : Bool) : Entry :=
  ⟨group join fund,⟨12,0⟩,⟨15,0⟩,recorded⟩

def cash : Item Delivery := ⟨14,17,⟨8,0⟩,⟨7,2,3,.money 1,20000⟩⟩
def transaction : Event :=
  ⟨{Cession.Trials.m with date:=⟨10,0⟩},Cession.Trials.deal true true 75000,some ⟨10,0⟩⟩
def split := docket (Cession.Trials.claim 120000) transaction ⟨12,0⟩ [cash] true
def record (x : Allocation) := [0,x.closed,x.openSum,x.count]
def trial (join fund recorded : Bool) (seen : Nat) : Option (List Nat) := do
  let s ← split
  match check (entry join fund recorded) ⟨12,0⟩ ⟨seen,0⟩ with
  | .inconsistent => none
  | .awaiting => some [1,0,0,0]
  | .noChange => some (record (pieces s none))
  | .applied g => some (record (pieces s (some g)))

theorem matter : (split.map fun s =>
    (s.prior.b.creditor,s.prior.b.units,s.acquired.b.creditor,s.acquired.b.units)) =
      some (3,25000,6,75000) ∧
    docket (Cession.Trials.claim 120000) transaction ⟨12,0⟩ [cash,cash] true=none ∧
    docket (Cession.Trials.claim 120000) transaction ⟨12,0⟩
      [{cash with what:={cash.what with recipient:=6}}] true=none := by
  repeat' first | apply And.intro | rfl

theorem full (j f r : Bool) (seen : Nat) :
    trial j f r seen=
      if seen<12 then none else if seen<15 then some [1,0,0,0]
      else if !r then some [0,0,100000,2] else if f then some [0,100000,0,0]
      else some [0,25000,75000,1] := by
  have k (n : Nat) : Moment.through ⟨n,0⟩ ⟨seen,0⟩=decide (n≤seen) := by
    apply Bool.eq_iff_iff.mpr;rw [Moment.through_iff];simp;omega
  have g : Moment.through ⟨12,0⟩ ⟨15,0⟩=true := by rfl
  have m : Moment.through ⟨12,0⟩ ⟨12,0⟩=true := by rfl
  unfold trial check entry
  simp only [k,g,m]
  by_cases a : seen<12
  · simp [a,Nat.not_le.mpr a]
  · by_cases b : seen<15
    · simp [a,b,Nat.le_of_not_gt a,Nat.not_le.mpr b];exact ⟨_,rfl⟩
    · cases j <;> cases f <;> cases r <;>
        simp [a,b,Nat.le_of_not_gt a,Nat.le_of_not_gt b] <;> exact ⟨_,rfl,rfl⟩

theorem difference (j : Bool) (seen : Nat) :
    trial j false true seen≠trial j true true seen ↔ 15≤seen := by
  simp only [full]
  by_cases a : seen<12 <;> by_cases b : seen<15 <;> simp [a,b] <;> omega
end File
end Dogma.Unity.Register
