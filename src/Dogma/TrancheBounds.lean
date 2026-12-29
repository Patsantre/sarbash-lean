import Dogma.RepeatParts
set_option autoImplicit false
namespace Dogma.Repeat.Slice



structure Totals where
  capacity : Nat
  priorCash : Nat
  finalCash : Nat
  offset : Nat
  deriving Repr, DecidableEq

def Valid (a : Totals) :=
  0<a.capacity ∧ 0<a.finalCash ∧ a.capacity≤a.priorCash+a.finalCash+a.offset
instance (a) : Decidable (Valid a) := by unfold Valid;infer_instance

def lower (a : Totals) := max 1 (a.capacity-a.offset)
def upper (a : Totals) := min a.capacity (a.priorCash+a.finalCash)
def least (a : Totals) (s : Nat) := max 1 (s-a.priorCash)
def most (a : Totals) (s : Nat) := min s a.finalCash

def Assigned (a : Totals) (s last : Nat) :=
  ∃ earlier net, earlier≤a.priorCash ∧ net≤a.offset ∧ 0<last ∧ last≤a.finalCash ∧
    earlier+last=s ∧ s+net=a.capacity

theorem exact_iff (a s k) :
    Assigned a s k ↔ lower a≤s ∧ s≤upper a ∧ least a s≤k ∧ k≤most a s := by
  unfold lower upper least most
  constructor
  · rintro ⟨x,y,t⟩;omega
  · intro h
    exact ⟨s-k,a.capacity-s,by omega⟩

theorem nonempty (a) : lower a≤upper a ∧ 0<a.finalCash ↔ Valid a := by
  unfold lower upper Valid;omega

theorem range_iff (a s) :
    (∃ k, Assigned a s k) ↔ Valid a ∧ lower a≤s ∧ s≤upper a := by
  simp only [exact_iff]
  unfold Valid lower upper least most
  constructor
  · rintro ⟨_,e⟩;omega
  · intro h;exact ⟨min s a.finalCash,by omega⟩

theorem limits (a) (h : Valid a) :
    Assigned a (lower a) (least a (lower a)) ∧
    Assigned a (upper a) (most a (upper a)) := by
  simp only [exact_iff]
  unfold Valid at h
  unfold lower upper least most
  omega

inductive Support where
  | all
  | someOnly
  | never
  | invalid
  deriving Repr, DecidableEq

def verdict (a : Totals) (q : Nat) :=
  if Valid a then
    if q≤lower a then Support.all
    else if q≤upper a then .someOnly else .never
  else .invalid

theorem every (a q) :
    verdict a q=.all ↔ (∃ s k, Assigned a s k) ∧ ∀ s k, Assigned a s k → q≤s := by
  constructor
  · intro h
    simp only [verdict] at h
    split at h
    · rename_i v
      split at h
      · rename_i e
        exact ⟨⟨_,_,(limits _ v).1⟩,fun _ _ p => Nat.le_trans e ((exact_iff ..).mp p).1⟩
      · split at h <;> cases h
    · cases h
  · rintro ⟨⟨s,k,p⟩,g⟩
    have v := ((range_iff ..).mp ⟨k,p⟩).1
    simp [verdict,v,g _ _ (limits a v).1]

theorem mixed (a q) :
    verdict a q=.someOnly ↔
      (∃ s k, Assigned a s k ∧ s<q) ∧ (∃ s k, Assigned a s k ∧ q≤s) := by
  constructor
  · intro h
    unfold verdict at h
    split at h
    · rename_i v
      split at h
      · cases h
      · split at h
        · exact ⟨⟨_,_,(limits a v).1,by omega⟩,⟨_,_,(limits a v).2,by omega⟩⟩
        · cases h
    · cases h
  · rintro ⟨⟨s,k,p,x⟩,⟨t,j,e,y⟩⟩
    have v := ((range_iff ..).mp ⟨k,p⟩).1
    have lo := ((exact_iff ..).mp p).1
    have hi := ((exact_iff ..).mp e).2.1
    simp [verdict,v,show ¬q≤lower a by omega,show q≤upper a by omega]

theorem impossible (a q) :
    verdict a q=.never ↔ Valid a ∧ ∀ s k, Assigned a s k → s<q := by
  by_cases v : Valid a
  · have n := ((nonempty ..).mpr v).1
    constructor
    · intro h
      simp only [verdict,v,if_true] at h
      split at h
      · cases h
      · split at h
        · cases h
        · refine ⟨v,fun s k p => ?_⟩
          have hi := ((exact_iff ..).mp p).2.1
          omega
    · rintro ⟨_,u⟩
      have x := u _ _ (limits a v).2
      simp [verdict,v,show ¬q≤lower a by omega,show ¬q≤upper a by omega]
  · simp [verdict,v]

end Dogma.Repeat.Slice
