import Dogma.CoactorNoticeAmount




set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Priority.Notice

private theorem ending (xs : List Letter) (d : Letter) (P : Letter → Prop) :
    (∀ x ∈ xs ++ [d], P x) ↔ (∀ x ∈ xs, P x) ∧ P d := by
  constructor
  · exact fun h => ⟨fun x hx => h x (Joint.append.mpr (.inl hx)),
      h d (Joint.append.mpr (.inr (by simp)))⟩
  · rintro ⟨h,k⟩ x m
    rcases Joint.append.mp m with g|g
    · exact h x g
    · have eq : x=d := by simpa using g
      exact eq.symm ▸ k

private theorem ordered_end (xs : List Letter) (d : Letter) :
    Trace.Admissible (xs ++ [d]) ↔ Trace.Admissible xs ∧
      ∀ x ∈ xs, x.uid≠d.uid ∧ x.time.earlier d.time=true := by
  induction xs with
  | nil => simp [← Trace.ordered_iff, Trace.ordered]
  | cons x xs ih =>
    rw [List.cons_append]
    constructor
    · intro h
      cases h with
      | cons _ _ tail sep =>
        obtain ⟨s,a⟩ := ih.mp tail
        obtain ⟨z,id,w⟩ := (ending xs d _).mp sep
        exact ⟨.cons x xs s z,List.forall_mem_cons.mpr ⟨⟨id,(Moment.before_iff ..).mpr w⟩,a⟩⟩
    · rintro ⟨h,g⟩
      cases h with
      | cons _ _ tail sep =>
        obtain ⟨⟨id,w⟩,a⟩ := List.forall_mem_cons.mp g
        exact .cons _ _ (ih.mpr ⟨tail,a⟩)
          ((ending xs d _).mpr ⟨sep,id,(Moment.before_iff ..).mp w⟩)


def Fresh (f : File) (d : Letter) : Prop :=
  (∀ x ∈ entries f d.time, x.uid≠d.uid) ∧
  (∀ s ∈ f.signs, d.uid≠s.uid) ∧ ∀ y ∈ past f.bank d.time, d.uid≠y.uid

theorem separated_iff (f d) : Separated f d ↔ OpenSlot f d.time ∧ Fresh f d := by
  simp only [Separated, history, OpenSlot, Fresh, entries, ordered_end, ending]
  constructor
  · rintro ⟨⟨a,g⟩,⟨s,i⟩,⟨m,j⟩,⟨u,v⟩⟩
    exact ⟨⟨a,s,m,fun x h => ⟨(g x h).2,u x h⟩,v⟩,fun x h => (g x h).1,i,j⟩
  · rintro ⟨⟨a,s,m,g,v⟩,z,i,j⟩
    exact ⟨⟨a,fun x h => ⟨z x h,(g x h).1⟩⟩,⟨s,i⟩,⟨m,j⟩,⟨fun x h => (g x h).2,v⟩⟩



theorem answer_iff (f d b k) : answer f d b=some k ↔
    quote f d.time b=some k ∧ Delivered f f.a.last d ∧ Fresh f d := by
  rw [Priority.amount, separated_iff, computed]
  constructor
  · rintro ⟨a,⟨slot,id⟩,w,m,h,r⟩
    obtain ⟨_,_,⟨v,_⟩,_⟩ := (Allocation.result ..).mp h
    exact ⟨⟨⟨a,v,w.2.2.2.2.1,slot⟩,m,h,r⟩,w,id⟩
  · rintro ⟨⟨⟨a,_,_,slot⟩,m,h,r⟩,w,id⟩
    exact ⟨a,⟨slot,id⟩,w,m,h,r⟩

theorem mayDemand_iff (f d b n) (pos : 0<n) : MayDemand f d b n ↔
    MayApproach f d.time b n ∧ Delivered f f.a.last d ∧ Fresh f d := by
  constructor
  · rintro ⟨k,h,q⟩
    obtain ⟨p,w⟩ := (answer_iff ..).mp h
    exact ⟨⟨pos,k,p,q⟩,w⟩
  · rintro ⟨⟨_,k,p,q⟩,w⟩
    exact ⟨k,(answer_iff ..).mpr ⟨p,w⟩,q⟩

theorem unhanded {f d b n} (h : d.what.handed=false) : ¬ MayDemand f d b n := by
  rintro ⟨_,p,_⟩
  have w := ((answer_iff ..).mp p).2.1
  exact Bool.noConfusion (h.symm.trans w.2.2.2.2.2)

def before (f : File) (t : Moment) : File :=
  {f with steps:=f.steps.filter fun e => e.time.earlier t}

theorem prior_before (f t i) : Prior (before f t) t i ↔ Prior f t i := by
  constructor
  · rintro ⟨e,h,k⟩
    exact ⟨e,(List.mem_filter.mp h).1,k⟩
  · rintro ⟨e,h,w,g⟩
    exact ⟨e,List.mem_filter.mpr ⟨h,g⟩,w,g⟩

theorem first_before (f t) : First (before f t) t ↔ First f t := by
  have eq : (before f t).a=f.a := rfl
  cases r : f.a.rule <;> simp only [First, eq, r, prior_before]



def present (f : File) (d : Letter) : Bool :=
  decide (d ∈ f.steps) && Trace.ordered (entries f d.time)

theorem present_iff (f d) : present f d=true ↔
    d ∈ f.steps ∧ Trace.Admissible (entries f d.time) := by
  simp only [present, Bool.and_eq_true, decide_eq_true_eq, Trace.ordered_iff]

def Recorded (f : File) (d : Letter) : Prop :=
  d ∈ f.steps ∧ Trace.Admissible (entries f d.time) ∧
    Delivered f f.a.last d ∧ Fresh (before f d.time) d



def observed (f : File) (d : Letter) : Option Bool :=
  if present f d && valid f && Edition.choice f.a.book (f.signs.map extract) f.due none &&
      register (before f d.time) d && directed f f.a.last d
  then some (cleared f d.time) else none

theorem observed_iff (f d v) : observed f d=some v ↔
    Recorded f d ∧ Checked (before f d.time) d.time ∧ (v=true ↔ First f d.time) := by
  have gate : (present f d && valid f && Edition.choice f.a.book (f.signs.map extract)
      f.due none && register (before f d.time) d && directed f f.a.last d)=true ↔
      Recorded f d ∧ Checked (before f d.time) d.time := by
    simp only [Bool.and_eq_true, present_iff, valid_iff, Edition.criterion, register_iff,
      separated_iff, delivery]
    constructor
    · rintro ⟨⟨⟨⟨⟨a,z⟩,c⟩,k⟩,u,i⟩,w⟩
      exact ⟨⟨a,z,w,i⟩,c,k,w.2.2.2.2.1,u⟩
    · rintro ⟨⟨a,z,w,i⟩,c,k,_,u⟩
      exact ⟨⟨⟨⟨⟨a,z⟩,c⟩,k⟩,u,i⟩,w⟩
  unfold observed
  rw [← and_assoc, ← gate, ← cleared_iff]
  split
  · rename_i g
    rw [and_iff_right g, Option.some.injEq, eq_comm]
    exact Bool.eq_iff_iff
  · rename_i g
    simp [g]

theorem violation_iff (f d) : observed f d=some false ↔
    Recorded f d ∧ Checked (before f d.time) d.time ∧ Missed f d.time := by
  simp [observed_iff, missed_iff]

def audit (f : File) (d : Letter) (b : Allocation.Sheet) : Option Nat :=
  if present f d then answer (before f d.time) d b else none

theorem audit_iff (f d b k) : audit f d b=some k ↔
    Recorded f d ∧ quote (before f d.time) d.time b=some k := by
  have gate := present_iff f d
  unfold audit
  split
  · rename_i g
    obtain ⟨a,z⟩ := gate.mp g
    rw [answer_iff]
    exact ⟨fun ⟨p,w,i⟩ => ⟨⟨a,z,w,i⟩,p⟩,fun ⟨⟨_,_,w,i⟩,p⟩ => ⟨p,w,i⟩⟩
  · rename_i g
    exact ⟨fun h => (by cases h), fun ⟨⟨a,z,_⟩,_⟩ => False.elim (g (gate.mpr ⟨a,z⟩))⟩


theorem audit_positive_iff (f d b n) (pos : 0<n) :
    (∃ k, audit f d b=some k ∧ n≤k) ↔
    Recorded f d ∧ Checked (before f d.time) d.time ∧ Ledger f d.time b ∧
      First f d.time ∧ Room f d.time n := by
  rw [← first_before f d.time]
  constructor
  · rintro ⟨k,p,q⟩
    obtain ⟨w,h⟩ := (audit_iff ..).mp p
    exact ⟨w,((approach_iff ..).mp ⟨pos,k,h,q⟩).2⟩
  · rintro ⟨w,h⟩
    obtain ⟨_,k,p,q⟩ := (approach_iff (before f d.time) d.time b n).mpr ⟨pos,h⟩
    exact ⟨k,(audit_iff ..).mpr ⟨w,p⟩,q⟩

theorem audit_by_order (f d b n) (pos : 0<n) :
    (∃ k, audit f d b=some k ∧ n≤k) ↔
    observed f d=some true ∧ Ledger f d.time b ∧ Room f d.time n := by
  rw [audit_positive_iff _ _ _ _ pos, observed_iff, eq_self_iff_true, true_iff]
  exact ⟨fun ⟨w,c,z,a,r⟩ => ⟨⟨w,c,a⟩,z,r⟩,fun ⟨⟨w,c,a⟩,z,r⟩ => ⟨w,c,z,a,r⟩⟩

theorem absent {f d} (h : d ∉ f.steps) (b : Allocation.Sheet) :
    observed f d=none ∧ audit f d b=none := by
  simp [observed, audit, present, h]

end Dogma.Personal.Team.Book.Account.Priority.Notice
