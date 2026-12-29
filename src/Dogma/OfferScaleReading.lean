import Dogma.QualitySampleTests
import Dogma.Recipient




set_option autoImplicit false

namespace Dogma.OfferScale
open Quality Quality.Sample Standard.Conform

def inquiry (o : Order) (minimum : Nat) (options : List Result) : Inquiry :=
  ⟨o, [Quality.Sample.Tests.threshold true minimum], options, .jointly⟩

def quality (o : Order) (minimum : Nat) (options : List Result)
    (e : Event) (t : Moment) (s : Proof) :=
  Sample.compare (inquiry o minimum options) e t s



def Alternative (o : Order) (n : Nat) (xs : List Result) :=
  ∃ b ∈ xs, Exact .alternative o b.event ∧ b.event.received = true ∧
    Standard.consistent o.atPlace = true ∧ n ≤ b.reading

private theorem accepts_minimum (n : Nat) (a : Result) :
    accepts .jointly ((Quality.Sample.Tests.threshold true n).interpret .supply ⟨10,n⟩) a =
      decide (n ≤ a.reading) := by
  change (decide (n ≤ a.reading) && true) = _
  exact Bool.and_true _

private theorem grade_minimum (n : Nat) (xs : List Result) (a : Result) :
    grade .jointly (Quality.Sample.Tests.threshold true n) xs a =
      if n ≤ a.reading then Evidence.yes
      else if xs.any (fun b => decide (n ≤ b.reading)) then .no else .unknown := by
  change verify .jointly ((Quality.Sample.Tests.threshold true n).interpret .supply ⟨10,n⟩) xs a = _
  have f := funext (accepts_minimum n)
  simp only [verify, f, decide_eq_true_eq]

theorem quality_yes_iff (o n xs e t s) :
    quality o n xs e t s = .yes ↔ Linked e t s ∧ n ≤ s.what.reading := by
  cases h : binds e t s <;>
    simp [quality, Sample.compare, h, ← attached, Joint.positive, complete, inquiry, grade_minimum]
  split <;> simp_all

theorem quality_no_iff (o n xs e t s) :
    quality o n xs e t s = .no ↔
      Linked e t s ∧ s.what.reading < n ∧ Alternative o n xs := by
  have enough : ∀ a, grade .jointly (Quality.Sample.Tests.threshold true n)
      (Sample.feasible (inquiry o n xs)) a = .yes ↔ n ≤ a.reading := by
    intro a
    rw [grade_minimum]
    split <;> simp_all <;> split <;> simp_all
  have witness : ((Sample.feasible (inquiry o n xs)).any
      (fun b => decide (n ≤ b.reading))) = true ↔ Alternative o n xs := by
    simp only [List.any_eq_true, Sample.possible, decide_eq_true_eq, Alternative, inquiry, and_assoc]
  have below (a : Result) : grade .jointly (Quality.Sample.Tests.threshold true n)
      (Sample.feasible (inquiry o n xs)) a = .no ↔ a.reading < n ∧ Alternative o n xs := by
    rw [grade_minimum, ← witness]
    cases (Sample.feasible (inquiry o n xs)).any (fun b => decide (n ≤ b.reading)) <;>
      by_cases h : n ≤ a.reading <;> simp [h, ← Nat.not_le]
  rw [quality, deficient]
  simp only [show (inquiry o n xs).applicable = [Quality.Sample.Tests.threshold true n] from rfl,
    show (inquiry o n xs).v = .jointly from rfl,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, forall_eq, below, enough]
  simp [inquiry, Alternative, and_assoc]

theorem quality_ne_conflict (o n xs e t s) : quality o n xs e t s ≠ .conflict := by
  unfold quality Sample.compare
  split
  · unfold Joint.strong
    split
    · decide
    simp only [inquiry, assess, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      grade_minimum]
    split <;> simp <;> split <;> simp
  · decide

theorem quality_unknown_iff (o n xs e t s) :
    quality o n xs e t s = .unknown ↔
      ¬ Linked e t s ∨ (s.what.reading < n ∧ ¬ Alternative o n xs) := by
  have status (z : Evidence) (h : z ≠ .conflict) :
      z = .unknown ↔ ¬ z = .yes ∧ ¬ z = .no := by cases z <;> simp_all
  rw [status _ (quality_ne_conflict o n xs e t s), quality_yes_iff, quality_no_iff]
  by_cases l : Linked e t s
  · by_cases k : n ≤ s.what.reading <;> simp [l, ← Nat.not_le, k]
  simp [l]


theorem unlinked {o n xs e t s} (h : ¬ Linked e t s) :
    quality o n xs e t s = .unknown := by
  simp [quality, Sample.compare, attached, h]



def Authorized (b : Bond) (ms : List Recipient.Mandate) (a : Item Delivery) :=
  a.what.recipient = b.creditor ∨ ∃ m ∈ ms, m.who = a.what.recipient ∧
    m.byWhom = b.creditor ∧ m.which = b.key ∧ m.deal = b.deal ∧
    m.capacity.onDate a.time = .valid

def file (b : Bond) (ms : List Recipient.Mandate) : Recipient.File := ⟨b, ms, [], true⟩

theorem authorized_iff (b ms a) :
    Recipient.arrives (file b ms) a = true ↔ Authorized b ms a :=
  Recipient.arrives_iff _ _

theorem also_protected {b ms a} (h : Authorized b ms a) :
    Recipient.atSource .author (file b ms) a = true := by
  rw [Recipient.source_iff]
  rcases h with self | ⟨m,mem,who,byWhom,key,deal,valid⟩
  · exact .inl self
  exact .inr (.inl ⟨m,mem,who,byWhom,key,deal,.inl valid⟩)

theorem period_iff (b : Bond) (a : Item Delivery) (l r : Moment)
    (other : a.what.recipient ≠ b.creditor) :
    Authorized b [⟨a.what.recipient,b.creditor,b.key,b.deal,.period l r⟩] a ↔
      l.through a.time = true ∧ a.time.earlier r = true := by
  simp [Authorized, other, Recipient.period_iff]

end Dogma.OfferScale
