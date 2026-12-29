import Dogma.OptionalDemand



set_option autoImplicit false

namespace Dogma.Optional.Demand
open Alternative Time

def Before (m n : Moment) := m.earlier n = true

def Intervention (i : Input) (s : Step) (o : Option Step) (rel : Moment → Moment → Prop) :=
  ∃ e, o = some e ∧ At i.a i.z.principal i.t i.a.k i.a.d e ∧
    i.a.deadline.earlier e.time = true ∧ rel e.time s.time

def Obstacle (r : Rule) (i : Input) (s : Step) (rel : Moment → Moment → Prop) :=
  (r = .firstDemand ∧ Intervention i s i.h.demand rel) ∨
  ((r = .firstDemand ∨ r = .litigation) ∧ Intervention i s i.h.suit rel)

theorem split_block (i : Input) (s o) :
    Blocks i.a i.z i.t s o ↔ Intervention i s o Before ∨ Intervention i s o Eq := by
  cases o <;> simp [Blocks,Intervention,Before,Moment.through,and_or_left,or_comm,exists_or]

theorem earlier_block (i : Input) (s o) :
    priorBarrier i.a i.z i.t s o = true ↔ Intervention i s o Before := by
  cases o <;>
    simp [priorBarrier,barrier_iff,Blocks,Intervention,Option.any,Before,Moment.through,and_assoc]
  exact fun _ _ e => .inr e

theorem equal_block (i : Input) (s o) :
    overlap i.a i.z i.t s o = true ↔ Intervention i s o Eq := by
  cases o <;>
    simp [overlap,barrier_iff,Blocks,Intervention,Option.any,Moment.through,and_assoc]
  exact fun _ _ e => .inl e

theorem window_iff (r i s) :
    Window r i s ↔ (r = .deadline → s.time.through i.a.deadline = true) ∧
      ¬ Obstacle r i s Before ∧ ¬ Obstacle r i s Eq := by
  cases r <;>
    simp [Window,Obstacle,split_block,and_assoc,and_comm,and_left_comm]

theorem undecided_iff (r) (i : Input) (s) :
    undecided r i.a i.z i.t i.h s = true ↔ At i.a i.z.backup i.t i.a.d i.a.k s ∧
      ¬ Obstacle r i s Before ∧ Obstacle r i s Eq := by
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [undecided,Bool.and_eq_true,Bool.or_eq_true,neg,alreadyBlocked,
    earlier_block,equal_block,beq_iff_eq,at_iff,Obstacle,and_assoc,and_left_comm,and_comm]

theorem right_priority (r i s) :
    right r i s = .priority ↔ At i.a i.z.backup i.t i.a.d i.a.k s ∧
      ¬ Obstacle r i s Before ∧ Obstacle r i s Eq := by
  rw [← undecided_iff,right,assess]
  split
  · next k =>
    have w := ((window_iff ..).mp ((begun_iff ..).mp ((usable_iff ..).mp k)).2).2.2
    exact iff_of_false (by decide) (fun h => w ((undecided_iff ..).mp h).2.2)
  · split <;> simp_all

theorem after_iff (m n : Moment) : m.earlier n = true ↔ ¬ n.through m = true := by
  rw [Moment.before_iff,Moment.through_iff]
  omega

theorem right_no (r i s) :
    right r i s = .no ↔ ¬ At i.a i.z.backup i.t i.a.d i.a.k s ∨
      (r = .deadline ∧ i.a.deadline.earlier s.time = true) ∨ Obstacle r i s Before := by
  have no (p : Verdict) : p = .no ↔ p ≠ .yes ∧ p ≠ .priority := by cases p <;> decide
  rw [no,Ne,Ne,right_iff,right_priority,window_iff,after_iff]
  by_cases a : At i.a i.z.backup i.t i.a.d i.a.k s
  · by_cases r' : r = .deadline
    · simp [a,r',Obstacle]
    · by_cases e : Obstacle r i s Eq <;> simp [a,r',e]
  · simp [a]

theorem no_early_block (i : Input) (s : Step) (o)
    (h : s.time.through i.a.deadline = true) :
    ¬ Blocks i.a i.z i.t s o := by
  rintro ⟨e,_,_,later,le⟩
  simp only [Moment.through_iff,Moment.before_iff] at h later le
  omega

theorem early_window (r i s) (h : s.time.through i.a.deadline = true) :
    Window r i s := by
  cases r <;> simp [Window,h,no_early_block i s _ h]

theorem early_right (r i s) (h : s.time.through i.a.deadline = true) :
    right r i s = right .deadline i s := by
  have eq (p q : Verdict) (yes : p = .yes ↔ q = .yes)
      (wait : p = .priority ↔ q = .priority) : p = q := by
    cases p <;> cases q <;> simp_all
  apply eq
  · rw [right_iff,right_iff]
    simp [early_window r i s h,early_window .deadline i s h]
  · rw [right_priority,right_priority]
    simp [((window_iff ..).mp (early_window r i s h)).2.2,
          ((window_iff ..).mp (early_window .deadline i s h)).2.2]

theorem early_same (r) (i : Input) (b) (k : i.h.tender = some b)
    (h : b.start.time.through i.a.deadline = true) :
    proposal r i = proposal .deadline i ∧ due r i = due .deadline i ∧
    performance r i = performance .deadline i := by
  simp only [performance,due,proposal,k,early_right r i b.start h,true_and]

theorem deadline_never_open (i : Input) (b) (k : i.h.tender = some b) :
    due .deadline i ≠ .priority ∧ performance .deadline i ≠ .priority := by
  simp [performance,restrict_priority,due_priority _ i b k,right_priority,Obstacle]


theorem legacy (i : Input) (v : Valid i) (b) (k : i.h.tender = some b) :
    obliged i.x i.z i.t b = some (decide (due .deadline i = .yes)) ∧
    complete i.x i.z i.t b = some (decide (performance .deadline i = .yes)) := by
  have g := (scope_iff ..).mpr v.1
  have same (u : Bool) (p : Prop) [Decidable p] (j : u = true ↔ p) :
      u = decide p := by cases u <;> simp_all
  simp only [obliged,complete,g,if_true,Option.some.injEq]
  constructor
  · apply same
    rw [must_accept,due_iff _ _ b k]
    rfl
  · apply same
    rw [completedOn_iff,performance_iff _ _ b k,due_iff _ _ b k]
    simp only [Window,and_assoc]

theorem legacy_early (r) (i : Input) (v : Valid i) (b) (k : i.h.tender = some b)
    (h : b.start.time.through i.a.deadline = true) :
    obliged i.x i.z i.t b = some (decide (due r i = .yes)) ∧
    complete i.x i.z i.t b = some (decide (performance r i = .yes)) := by
  obtain ⟨_,d,e⟩ := early_same r i b k h
  rw [d,e]
  exact legacy i v b k



theorem gap (r) (i : Input) (v : Valid i) (b) (k : i.h.tender = some b) :
    (due r i = .yes ∧ obliged i.x i.z i.t b = some false) ↔
    Corresponds i.a i.z i.t b ∧ i.a.deadline.earlier b.start.time = true ∧
      Window r i b.start := by
  rw [(legacy i v b k).1,Option.some.injEq,decide_eq_false_iff_not,
      due_iff r _ _ k,due_iff .deadline _ _ k,after_iff]
  by_cases c : Corresponds i.a i.z i.t b <;> simp [c,Window,and_comm]

theorem complete_gap (r) (i : Input) (v : Valid i) (b) (k : i.h.tender = some b) :
    (performance r i = .yes ∧ complete i.x i.z i.t b = some false) ↔
    Corresponds i.a i.z i.t b ∧ i.a.deadline.earlier b.start.time = true ∧
      Window r i b.start ∧ Accepted i.a i.z i.t b := by
  rw [(legacy i v b k).2,Option.some.injEq,decide_eq_false_iff_not,
      performance_iff r _ _ k,performance_iff .deadline _ _ k]
  by_cases a : Accepted i.a i.z i.t b
  · have j := gap r i v b k
    rw [(legacy i v b k).1,Option.some.injEq,decide_eq_false_iff_not] at j
    simp only [a,and_true,j]
  · simp [a]


theorem inclusions (i : Input) (b) (k : i.h.tender = some b) :
    (due .deadline i = .yes → due .firstDemand i = .yes) ∧
    (due .firstDemand i = .yes → due .litigation i = .yes) ∧
    (due .litigation i = .yes → due .observed i = .yes) := by
  simp only [due_iff _ i b k]
  exact ⟨fun ⟨c,w⟩ => ⟨c,early_window _ _ _ w⟩,
    fun ⟨c,w⟩ => ⟨c,w.2⟩,fun ⟨c,_⟩ => ⟨c,True.intro⟩⟩



theorem change_iff (r) (i : Input) (b) (k : i.h.tender = some b) :
    (due r i ≠ due .deadline i ↔
      Corresponds i.a i.z i.t b ∧ i.a.deadline.earlier b.start.time = true ∧
      r ≠ .deadline ∧ ¬ Obstacle r i b.start Before) ∧
    (performance r i ≠ performance .deadline i ↔
      due r i ≠ due .deadline i ∧ Accepted i.a i.z i.t b) := by
  constructor
  · rw [after_iff]
    by_cases h : b.start.time.through i.a.deadline = true
    · simp [h,(early_same r i b k h).2.1]
    by_cases c : Corresponds i.a i.z i.t b
    · have bad : right .deadline i b.start = .no :=
        (right_no ..).mpr (.inr (.inl ⟨rfl,(after_iff ..).mpr h⟩))
      simp [due,Verdict.restrict,proposal,k,Option.any,correct_iff,c,bad,h]
      rw [right_no,after_iff]
      simp [c.2.1,h]
    · simp [due,Verdict.restrict,k,Option.any,correct_iff,c]
  · rw [← acknowledged_iff i b k]
    cases j : acknowledged i <;> simp [performance,Verdict.restrict,j]



theorem demand_suit (i : Input) (b) (k : i.h.tender = some b) :
    (due .litigation i = .yes ∧ due .firstDemand i ≠ .yes) ↔
      Corresponds i.a i.z i.t b ∧ Blocks i.a i.z i.t b.start i.h.demand ∧
      ¬ Blocks i.a i.z i.t b.start i.h.suit := by
  rw [Ne,due_iff _ _ _ k,due_iff _ _ _ k]
  by_cases c : Corresponds i.a i.z i.t b <;>
    by_cases s : Blocks i.a i.z i.t b.start i.h.suit <;> simp [c,s,Window]

theorem suit_unlimited (i : Input) (b) (k : i.h.tender = some b) :
    (due .observed i = .yes ∧ due .litigation i ≠ .yes) ↔
      Corresponds i.a i.z i.t b ∧ Blocks i.a i.z i.t b.start i.h.suit := by
  rw [Ne,due_iff _ _ _ k,due_iff _ _ _ k]
  by_cases c : Corresponds i.a i.z i.t b <;> simp [c,Window]

theorem same_unlimited (i : Input) :
    proposal .observed i = proposal .literal i ∧ due .observed i = due .literal i ∧
    performance .observed i = performance .literal i := by
  have p : proposal .observed i = proposal .literal i := by
    cases k : i.h.tender <;> simp only [proposal,k] <;> rfl
  simp only [performance,due,p,true_and]



def units (b : Tender) (n : Nat) :=
  {b with offer := {b.offer with what := {b.offer.what with units := n}}}

theorem quantity (r : Rule) (i : Input) (b : Tender) (n : Nat) :
    due r {i with h := {i.h with tender := some (units b n)}} = .yes ↔
      n = i.z.backup.units ∧ Corresponds i.a i.z i.t (units b i.z.backup.units) ∧
      Window r i b.start := by
  let j := {i with h := {i.h with tender := some (units b n)}}
  rw [due_iff r j (units b n) rfl]
  have eq : Window r j (units b n).start ↔ Window r i b.start := by cases r <;> rfl
  rw [eq]
  constructor
  · rintro ⟨c,w⟩
    have h : n = i.z.backup.units := c.2.2.2.2.2.2.2
    exact ⟨h,by rw [← h]; exact c,w⟩
  · rintro ⟨h,c,w⟩
    refine ⟨?_,w⟩
    change Corresponds i.a i.z i.t (units b n)
    rw [h]
    exact c

theorem direction (r) (i : Input) (b) (k : i.h.tender = some b) (d : due r i = .yes) :
    b.start.what.actor = i.a.d ∧ b.start.what.to = i.a.k ∧
    b.offer.what.giver = i.a.d ∧ b.offer.what.recipient = i.a.k ∧
    b.offer.what.object = i.z.backup.object ∧ b.offer.what.units = i.z.backup.units ∧
    i.a.d ≠ i.a.k := by
  obtain ⟨⟨g,s,_,_,_,_,⟨_,_,p,_⟩,n⟩,_⟩ := (due_iff _ _ b k).mp d
  exact ⟨s.2.2.1,s.2.2.2.1,p.1.symm,p.2.1.symm,p.2.2.2.1.symm,n,g.1.1⟩



theorem purpose (r) (i : Input) (v : Valid i) (m : Purpose.Record)
    (k : i.h.tender = some (Purpose.tender m i.z.backup))
    (early : m.step.time.through i.a.deadline = true) :
    Purpose.Outcome.replaced ∈ Purpose.answers i.x i.z i.t m ↔
      (∀ a, m.step.what.named = some a → a = i.z.backup) ∧ performance r i = .yes := by
  rw [Purpose.backup,←complete_iff,(legacy_early r i v _ k early).2]
  simp

theorem one_use (r) (i : Input) (m : Purpose.Record) (n)
    (main : Purpose.Outcome.rest n ∈ Purpose.answers i.x i.z i.t m)
    (named : ∀ a, m.step.what.named = some a → a = i.z.backup)
    (done : performance r i = .yes)
    (k : i.h.tender = some (Purpose.tender m i.z.backup)) :
    m.step.what.named = none ∧ m.paid.what.units + n = i.z.principal.units := by
  obtain ⟨v,_,s,_⟩ := (Purpose.ordinary ..).mp main
  have c := ((due_iff _ _ _ k).mp ((performance_iff _ _ _ k).mp done).1).1
  have w := (owesReplacement ..).mpr
    ⟨((scope_iff ..).mp v).1,((scope_iff ..).mp v).2,c,s.2.2.2.2.2.2⟩
  have u := ((performance_iff _ _ _ k).mp done).2
  exact ⟨Purpose.ambiguity _ _ _ _ _ main ((Purpose.backup ..).mpr ⟨named,w,u⟩),
    (Purpose.noMainAgain _ _ _ _ _ r main).2⟩

end Dogma.Optional.Demand
