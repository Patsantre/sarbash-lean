import Dogma.JoinedPayCases
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments
open Cession Offset
inductive Issue where
  | original (why : Events.Gate)
  | orderOrId
  | badRows (bad : List (Item Delivery))
  deriving Repr, DecidableEq

def doubtful (b : File) := b.more.filter (fun x => !valid b.original x)

def reason (b : File) : Option Issue :=
  if b.original.gate≠.ready then some (.original b.original.gate)
  else if Trace.ordered (b.original.cash::b.more)=false then some .orderOrId
  else if doubtful b=[] then none else some (.badRows (doubtful b))

theorem identified (b : File) (x) :
    x ∈ doubtful b ↔ x ∈ b.more ∧ ¬ Row b.original x := by
  simp only [doubtful,List.mem_filter,←valid_iff,Bool.not_eq_true',Bool.not_eq_true]

theorem explanation (b : File) : reason b=none ↔ Regular b := by
  have eq : doubtful b=[] ↔ ∀ x ∈ b.more, Row b.original x := by
    simp [doubtful,List.filter_eq_nil,←valid_iff]
  simp only [reason,Regular,←eq,←Events.supported,←Trace.ordered_iff]
  cases b.original.gate <;> cases Trace.ordered (b.original.cash::b.more) <;>
    by_cases x : doubtful b=[] <;> simp [x]

theorem each (b : File) (t : Text) (j : Allocation) :
    (∃ k y, (Plan.mk t j k, y) ∈ (run b).answers) ↔ Regular b := by
  constructor
  · rintro ⟨k,y,d⟩
    exact ((run_iff _ _ _).mp d).1
  · intro h
    obtain ⟨k,x,z⟩ := (b.original.real t j).mpr h.1
    exact ⟨k,_,(run_iff _ _ _).mpr ⟨h,
      ((b.original.exact_rows _ _).mp z).2.1,(result_iff _ h _ _).mp rfl⟩⟩

theorem refusal (b : File) : (run b).answers=[] ↔ reason b≠none := by
  rw [Ne,explanation]
  constructor
  · intro none h
    obtain ⟨k,y,d⟩ := (each b .could .free).mpr h
    rw [none] at d
    cases d
  · intro h
    exact if_neg (fun g => h ((ready b).mp g))



structure Opinion where
  input : File
  refusal : Option Issue
  decisions : List (Plan × Conclusion)

def evaluate (b : File) : Opinion := ⟨b,reason b,(run b).answers⟩

theorem exact (b p y) : (p,y) ∈ (evaluate b).decisions ↔
    (evaluate b).refusal=none ∧ b.original.other.noBar.allows p.noBar=true ∧ Valid b p y := by
  change (p,y) ∈ (run b).answers ↔ reason b=none ∧ _
  rw [explanation,run_iff]

theorem both (b : File) (t : Text) (j : Allocation) (h : Regular b) :
    ((∃ y, (Plan.mk t j true,y) ∈ (evaluate b).decisions) ∧
     (∃ y, (Plan.mk t j false,y) ∈ (evaluate b).decisions)) ↔ b.original.other.noBar=.unknown := by
  have pair : ∀ k, (∃ y, (Plan.mk t j k,y) ∈ (evaluate b).decisions) ↔
      b.original.other.noBar.allows k=true := by
    intro k
    constructor
    · rintro ⟨y,d⟩
      exact ((run_iff b _ _).mp d).2.1
    · intro ok
      exact ⟨_,(run_iff _ _ _).mpr ⟨h,ok,(result_iff _ h _ _).mp rfl⟩⟩
  rw [pair,pair]
  cases b.original.other.noBar <;> decide

end Dogma.Joined.Payments
