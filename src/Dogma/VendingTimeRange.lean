import Dogma.VendingDuty


set_option autoImplicit false
namespace Dogma.Timing.Vending.Visit.Duty.Boundary

inductive Delay where
  | clear | late | needsReading
  deriving DecidableEq, Repr

structure Observation where
  issued : Bool
  delay : Delay
  deriving DecidableEq, Repr

def Range (k : Nat) : Prop := 0 < k ∧ k < 30

def Supports (f : File) (t : Moment) : Delay → Prop
  | .clear => ∀ k, Range k → ¬ Miss f t k
  | .late => ∀ k, Range k → Miss f t k
  | .needsReading =>
      (∃ k, Range k ∧ Miss f t k) ∧ (∃ k, Range k ∧ ¬ Miss f t k)

theorem low (f t) : Supports f t .clear ↔ ¬ Miss f t 1 :=
  ⟨fun h => h 1 (by unfold Range; decide),
   fun h k b e => h (earlier e b.1)⟩

theorem high (f t) : Supports f t .late ↔ Miss f t 29 :=
  ⟨fun h => h 29 (by unfold Range; decide),
   fun h k b => earlier h (by unfold Range at b; omega)⟩

theorem open_iff (f t) : Supports f t .needsReading ↔
    Miss f t 1 ∧ ¬ Miss f t 29 := by
  constructor
  · rintro ⟨⟨k,b,e⟩,⟨l,c,d⟩⟩
    exact ⟨earlier e b.1, fun h => d (earlier h (by unfold Range at c; omega))⟩
  · exact fun h => ⟨⟨1,by unfold Range; decide,h.1⟩,⟨29,by unfold Range; decide,h.2⟩⟩

def assess (f : File) (t : Moment) : Observation :=
  let x := finding f t 1
  let y := finding f t 29
  ⟨x.delivered, if y.missed then .late else if x.missed then .needsReading else .clear⟩

theorem bounds {f t} (h : Record f t) (k : Nat) (p : 0 < k) :
    ((finding f t k).delivered = true ↔ Issued f t) ∧
    ((finding f t k).missed = true ↔ Miss f t k) := by
  have e : check f t (some k) = some (finding f t k) := by
    simp [check,(ready_iff ..).mpr ⟨h,p⟩]
  exact (check_iff .. |>.mp e).2.2

theorem classified {f t} (h : Record f t) (d) :
    (assess f t).delay=d ↔ Supports f t d := by
  have l := (bounds h 1 (by decide)).2
  have u := (bounds h 29 (by decide)).2
  have e : Miss f t 29 → Miss f t 1 := fun m => earlier m (by decide)
  cases d <;> simp only [assess,low,high,open_iff] <;> split
  all_goals first | split | skip
  all_goals simp_all

theorem verdict {f t} (h : Record f t) (x : Observation) :
    assess f t = x ↔ (x.issued=true ↔ Issued f t) ∧ Supports f t x.delay := by
  have b : (assess f t).issued=true ↔ Issued f t := (bounds h 1 (by decide)).1
  constructor
  · rintro rfl
    exact ⟨b,(classified h _).mp rfl⟩
  · rintro ⟨a,s⟩
    have d := (classified h _).mpr s
    have e : (assess f t).issued = x.issued := by
      cases p : (assess f t).issued <;> cases q : x.issued <;> simp_all
    cases a : assess f t
    cases x
    simp_all

end Dogma.Timing.Vending.Visit.Duty.Boundary
