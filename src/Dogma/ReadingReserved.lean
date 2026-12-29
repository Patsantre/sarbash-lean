import Dogma.ReadingReceiptTitle
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Repeat.Pathway.Cash
open Life Life.Ledger Mixed Revision Integrated Common

theorem mentioned_iff (xs n) :
    n ∈ mentioned xs ↔ ∃ x ∈ xs, n ∈ inside x.fact := by
  induction xs with
  | nil => simp [mentioned]
  | cons x xs ih =>
    rw [mentioned,Joint.append,ih]
    constructor
    · rintro (h|⟨e,h,r⟩)
      · exact ⟨x,List.mem_cons.mpr (Or.inl rfl),h⟩
      · exact ⟨e,List.mem_cons.mpr (Or.inr h),r⟩
    rintro ⟨e,h,r⟩
    rcases List.mem_cons.mp h with rfl|k
    · exact Or.inl r
    · exact Or.inr ⟨e,k,r⟩

theorem linked_iff (a n) :
    n ∈ linked a ↔ ∃ x, a=some x ∧ (x.call=n ∨ x.policy=n ∨ x.primary=some n) := by
  cases a with
  | none => simp [linked]
  | some x =>
    cases h : x.primary <;> simp [linked,h,Option.toList,eq_comm]

theorem prior_iff (i z n) :
    n ∈ reserved i z ↔ (∃ e ∈ z.history, e.id=n) ∨
    (∃ m ∈ i.input.story.rules.reimbursements, m.payment=n) ∨
    (∃ m ∈ i.input.story.rules.reimbursements, m.source=n) ∨
    (∃ x, i.input.story.rules.link=some x ∧ (x.call=n ∨ x.policy=n ∨ x.primary=some n)) ∨
    ∃ x ∈ z.history, n ∈ inside x.fact := by
  simp only [reserved,Joint.append,List.mem_map,mentioned_iff,linked_iff]

theorem freshStep (x t rs r) (h : Order x t rs) (used : r ∈ rs) : r.id ∉ x := by
  induction rs generalizing x t with
  | nil => cases used
  | cons a rs ih =>
    rw [Order] at h
    rcases List.mem_cons.mp used with rfl|u
    · exact h.1
    exact fun k => ih _ _ h.2.2 u (List.mem_cons.mpr (Or.inr k))

theorem reservedIDs (i s b) (ok : start i s=some b) (n) :
    n ∈ b.prior ↔ (∃ e ∈ i.input.story.raw.events, e.id=n) ∨
    (∃ m ∈ i.input.story.rules.reimbursements, m.payment=n) ∨
    (∃ m ∈ i.input.story.rules.reimbursements, m.source=n) ∨
    (∃ x, i.input.story.rules.link=some x ∧ (x.call=n ∨ x.policy=n ∨ x.primary=some n)) ∨
    ∃ x ∈ i.input.story.raw.events, n ∈ inside x.fact := by
  obtain ⟨z,e,_,_,_,emp,rfl⟩ := (start_iff ..).mp ok
  simp only [emptyStart,Bool.and_eq_true,beq_iff_eq] at emp
  simp only [prior_iff,emp.2]

variable {i : Integrated.Request} {s : Supplement} {t : Moment} {q : Plan}
  {rs : List Step} {d : Dossier}

theorem unused (ok : examine i s t q rs=some d)
    (w p z) (run : ⟨w,p,.ok z⟩ ∈ d.versions) (r) (row : r ∈ rs) :
    (∀ e ∈ i.input.story.raw.events, e.id≠r.id) ∧
    ∀ m ∈ i.input.story.rules.reimbursements, m.payment≠r.id ∧ m.source≠r.id := by
  have chosen := ((inspect_iff ..).mp ok).2.1
  have clear := freshStep _ _ _ _ (bothLimits ok w p z run).2.2 row
  rw [reservedIDs _ _ _ chosen] at clear
  exact ⟨fun e h a => clear (Or.inl ⟨e,h,a⟩),fun m h =>
    ⟨fun a => clear (Or.inr (Or.inl ⟨m,h,a⟩)),fun a => clear (Or.inr (Or.inr (Or.inl ⟨m,h,a⟩)))⟩⟩

theorem noReuse (ok : examine i s t q rs=some d)
    (w p z) (run : ⟨w,p,.ok z⟩ ∈ d.versions) (r) (row : r ∈ rs) :
    (∀ x, i.input.story.rules.link=some x → x.call≠r.id ∧ x.policy≠r.id ∧ x.primary≠some r.id) ∧
    (∀ x ∈ i.input.story.raw.events, r.id ∉ inside x.fact) := by
  have chosen := ((inspect_iff ..).mp ok).2.1
  have clear := freshStep _ _ _ _ (bothLimits ok w p z run).2.2 row
  rw [reservedIDs _ _ _ chosen] at clear
  have last := (not_or.mp (not_or.mp (not_or.mp clear).2).2).2
  simp only [not_or,not_exists,not_and] at last
  exact last

theorem freeMark (ok : examine i s t q rs=some d)
    (w p z) (run : ⟨w,p,.ok z⟩ ∈ d.versions) (u) (row : u ∈ z.h.file.receipts) :
    (∀ e ∈ i.input.story.raw.events, e.id≠u.event.id) ∧
    i.input.story.rules.reimbursements.filter (fun m => m.payment==u.event.id)=[] := by
  obtain ⟨r,g,_,_,_,_,_,_,rfl⟩ := ((inBook ok _ _ _ run).2 u).mp row
  obtain ⟨a,b⟩ := unused ok _ _ _ run _ g
  refine ⟨a,?_⟩
  change List.filter (fun m => m.payment==r.id) i.input.story.rules.reimbursements=[]
  cases h : i.input.story.rules.reimbursements.filter (fun m => m.payment==r.id) with
  | nil => rfl
  | cons x xs =>
    have member : x ∈ i.input.story.rules.reimbursements.filter (fun m => m.payment==r.id) :=
      h.symm ▸ List.mem_cons.mpr (Or.inl rfl)
    have k := List.mem_filter.mp member
    exact False.elim ((b x k.1).1 ((beq_iff_eq ..).mp k.2))

end Dogma.Repeat.Pathway.Cash
