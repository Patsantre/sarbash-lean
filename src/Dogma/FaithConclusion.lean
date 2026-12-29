import Dogma.FaithTalks
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Faith.Negotiations

inductive Finding where
  | observed | absent | undocumented
  deriving Repr, DecidableEq

def recorded (full seen : Bool) : Finding :=
  if seen then .observed else if full then .absent else .undocumented

structure Result where
  negotiations : Finding
  offeredAndSigned : Finding
  formed : Finding
  standard : Bool
  reference : Nat × Nat
  deriving Repr, DecidableEq



def assess (c : Participation) (u : Moment) (xs : List Act) (full : Bool) :=
  if c.field=.obligation ∧ c.left≠c.right ∧ Trace.ordered xs=true ∧ (closes c u xs).length≤1 then
    some (Result.mk (recorded full (talks c u xs)) (recorded full (short c u xs))
      (recorded full (!(closes c u xs).isEmpty))
      (duty c writer .forming c.left c.right .regard) (434,1))
  else none

def Account (c : Participation) (u : Moment) (xs : List Act) :=
  c.field=.obligation ∧ c.left≠c.right ∧ Trace.Admissible xs ∧ (closes c u xs).length≤1

theorem assess_iff (c u xs full y) :
    assess c u xs full=some y ↔ Account c u xs ∧
      y=⟨recorded full (talks c u xs),recorded full (short c u xs),
        recorded full (!(closes c u xs).isEmpty),true,(434,1)⟩ := by
  simp only [assess,Account,←Trace.ordered_iff]
  split
  · rename_i h
    have rule : duty c writer .forming c.left c.right .regard=true :=
      (duty_iff ..).mpr ⟨by simp [h.1],⟨h.2.1,Or.inl ⟨rfl,rfl⟩⟩,
        Or.inr ⟨Or.inl h.1,Or.inr rfl⟩⟩
    rw [rule,Option.some.injEq]
    exact ⟨fun e => ⟨h,e.symm⟩,fun q => q.2.symm⟩
  rename_i h
  exact iff_of_false (by simp) (fun t => h t.1)

theorem seen (a b) :
    (recorded a b=.observed ↔ b=true) ∧
    (recorded a b=.absent ↔ a=true ∧ b=false) ∧
    (recorded a b=.undocumented ↔ a=false ∧ b=false) := by
  cases a <;> cases b <;> simp [recorded]

theorem contacts (c u xs full y) (ok : assess c u xs full=some y) :
    let Has := ∃ e, During c u xs e ∧ e.what.type=.talks
    (y.negotiations=.observed ↔ Has) ∧
    (y.negotiations=.absent ↔ full=true ∧ ¬Has) ∧
    (y.negotiations=.undocumented ↔ full=false ∧ ¬Has) := by
  obtain ⟨_,rfl⟩ := (assess_iff ..).mp ok
  simp only [←talks_iff,Bool.not_eq_true]
  exact seen _ _

theorem formed (c u xs full y) (ok : assess c u xs full=some y) :
    (y.formed=.observed ↔ ∃ e ∈ xs, Here c u e ∧ e.what.type=.contract) ∧
    (y.offeredAndSigned=.observed ↔ short c u xs=true) ∧
    y.standard=true ∧ y.reference=(434,1) := by
  obtain ⟨_,rfl⟩ := (assess_iff ..).mp ok
  refine ⟨?_,(seen ..).1,rfl,rfl⟩
  simp only [←close_iff,(seen ..).1]
  cases closes c u xs with
  | nil => simp [List.isEmpty]
  | cons a old =>
    exact iff_of_true rfl ⟨a,List.mem_cons.mpr (Or.inl rfl)⟩

theorem noSubstitute (c : Participation) (id v x y stage standard) :
    duty {c with deal:=id} v stage x y standard=duty c v stage x y standard := rfl

end Dogma.Faith.Negotiations
