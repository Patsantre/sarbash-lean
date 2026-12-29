import Dogma.GrantDualTitle



set_option autoImplicit false
namespace Dogma.GrantDualTitle
open SoloGrant

def shown (f : File) (t : Moment) := history (view f t Text.first)
def taken (f : File) (t : Moment) := deliveries (view f t Text.first)

def entries (f : File) (t : Moment) (b : Bond) := (taken f t).filter b.direct

def valid (f : File) (t : Moment) :=
  Trace.ordered (shown f t) &&
  (shown f t).all (fun e => fits (view f t Text.first) e || fits (view f t Text.second) e) &&
  Trace.ordered (taken f t) &&
  decide ((entries f t f.text.first.task).length ≤ 1) &&
  decide ((entries f t f.text.second.task).length ≤ 1)

def Proper (f : File) (b : Bond) (e : Item Delivery) : Prop :=
  f.signed.earlier e.time = true ∧ e.uid ≠ b.source ∧ Qualifies b e ∧ e.what.units = 1

structure Ledger (f : File) (t : Moment) : Prop where
  ordered : Trace.Admissible (shown f t)
  related : ∀ e ∈ shown f t, Proper f f.text.first.task e ∨ Proper f f.text.second.task e
  receipts : Trace.Admissible (taken f t)
  first : (entries f t f.text.first.task).length ≤ 1
  second : (entries f t f.text.second.task).length ≤ 1

theorem valid_iff (f t) : valid f t = true ↔ Ledger f t := by
  have ok (s : Text → Record) (e : Item Delivery) :
      fits (view f t s) e = true ↔ Proper f (s f.text).task e := by
    simp [fits,Proper,direct_iff,obligation,view,and_assoc]
  simp only [valid,Bool.and_eq_true,Trace.ordered_iff,List.all_eq_true,Bool.or_eq_true,
    ok,decide_eq_true_eq,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun h => ⟨h.ordered,h.related,h.receipts,h.first,h.second⟩⟩

theorem taken_iff (f t e) : e ∈ taken f t ↔
    ∃ p ∈ f.items, p.event.time.through t = true ∧ p.taken = true ∧ p.event = e := by
  simp [taken,deliveries,counted,view,List.mem_map,List.mem_filter,and_assoc]

theorem included {f t e} (m : e ∈ taken f t) :
    e ∈ shown f t ∧ e.time.through t = true := by
  obtain ⟨p,h,u,_,rfl⟩ := (taken_iff ..).mp m
  exact ⟨List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨h,u⟩,rfl⟩,u⟩


def Handed (f : File) (t : Moment) (b : Bond) : Prop :=
  ∃ p ∈ f.items, p.event.time.through t = true ∧ p.taken = true ∧ Qualifies b p.event

theorem handed_iff (f t b) : Handed f t b ↔ ∃ e, e ∈ entries f t b := by
  simp only [entries,List.mem_filter,taken_iff,direct_iff]
  constructor
  · rintro ⟨p,h,u,a,q⟩
    exact ⟨_,⟨p,h,u,a,rfl⟩,q⟩
  · rintro ⟨_,⟨p,h,u,a,rfl⟩,q⟩
    exact ⟨p,h,u,a,q⟩

theorem count {f t} (h : Ledger f t) (b : Bond) :
    volume b t (taken f t) = (entries f t b).length := by
  have all (e) (m : e ∈ taken f t) : e.time.through t = true ∧ e.what.units = 1 := by
    obtain ⟨u,w⟩ := included m
    exact ⟨w,(h.related e u).elim (fun q => q.2.2.2) (fun q => q.2.2.2)⟩
  unfold entries
  generalize taken f t = es at all ⊢
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨cut,num⟩ := all _ (List.mem_cons_self ..)
    have tail := ih (fun x m => all x (List.mem_cons_of_mem _ m))
    cases d : b.direct e <;> simp [volume,List.filter,cut,num,d,tail,Nat.add_comm]

theorem zero_iff {f t} (h : Ledger f t) (b : Bond) :
    volume b t (taken f t) = 0 ↔ ¬ Handed f t b := by
  rw [count h,handed_iff]
  cases entries f t b with
  | nil => simp
  | cons e es =>
    exact iff_of_false (by simp) (fun x => x ⟨e,List.mem_cons_self ..⟩)


theorem noReplay {f t k l b e d} (s : Signed f t k l) (h : Ledger f t)
    (p : creates f t k l b = true)
    (a : e ∈ taken f t) (x : Qualifies b e)
    (c : d ∈ taken f t) (y : Qualifies b d) : e = d := by
  have le : (entries f t b).length ≤ 1 := by
    rcases (exactly s b).mp p with rfl|rfl
    · exact h.first
    · exact h.second
  have m : e ∈ entries f t b := List.mem_filter.mpr ⟨a,(direct_iff ..).mpr x⟩
  have n : d ∈ entries f t b := List.mem_filter.mpr ⟨c,(direct_iff ..).mpr y⟩
  generalize entries f t b = es at le m n
  cases es with
  | nil => cases m
  | cons v vs =>
    cases vs with
    | nil => simp at m n; exact m.trans n.symm
    | cons => simp at le

theorem disjoint {f t k l e d} (s : Signed f t k l) (h : Ledger f t)
    (a : e ∈ shown f t) (x : Qualifies f.text.first.task e)
    (c : d ∈ shown f t) (y : Qualifies f.text.second.task d) : e.uid ≠ d.uid := by
  intro z
  have eq := Trace.unique_id h.ordered a c z
  subst d
  exact s.keys (x.2.1.symm.trans y.2.1)


private theorem slices (ps : List Presentation) {s t : Moment} (st : s.through t = true) :
    let cut := fun u => ps.filter fun p => p.event.time.through u
    let past := fun e : Item Delivery => e.time.through s
    ((cut s).map Presentation.event = ((cut t).map Presentation.event).filter past) ∧
    (((cut s).filter Presentation.taken).map Presentation.event =
      (((cut t).filter Presentation.taken).map Presentation.event).filter past) := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,b⟩ := ih
    cases hs : p.event.time.through s <;> cases ht : p.event.time.through t
    · simp [List.filter,hs,ht,a,b]
    · cases v : p.taken <;> simp [List.filter,hs,ht,v,a,b]
    · simp only [Moment.through_iff] at hs ht st
      have ht' : p.event.time.through t = true := by
        rw [Moment.through_iff]
        omega
      exact False.elim (Bool.false_ne_true (ht.symm.trans ht'))
    · cases v : p.taken <;> simp [List.filter,hs,ht,v,a,b]

theorem earlierLists (f : File) {s t : Moment} (st : s.through t = true) :
    shown f s = (shown f t).filter (fun e => e.time.through s) ∧
    taken f s = (taken f t).filter (fun e => e.time.through s) := slices f.items st

private theorem shorter (es : List (Item Delivery)) (s : Moment) (b : Bond) :
    ((es.filter fun e => e.time.through s).filter b.direct).length ≤
    (es.filter b.direct).length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases u : e.time.through s <;> cases v : b.direct e <;>
      simp [List.filter,u,v] <;> omega

theorem earlierLedger {f : File} {s t : Moment} (h : Ledger f t) (st : s.through t = true) :
    Ledger f s := by
  obtain ⟨a,b⟩ := earlierLists f st
  constructor
  · rw [a]
    exact Trace.ordered_subset h.ordered _
  · rw [a]
    exact fun e m => h.related e (List.mem_filter.mp m).1
  · rw [b]
    exact Trace.ordered_subset h.receipts _
  · rw [entries,b]
    exact Nat.le_trans (shorter _ _ _) h.first
  · rw [entries,b]
    exact Nat.le_trans (shorter _ _ _) h.second

theorem handedAt_iff {f t k l b e} (g : Signed f t k l) (h : Ledger f t)
    (p : creates f t k l b = true) (m : e ∈ taken f t) (q : Qualifies b e)
    {s : Moment} (st : s.through t = true) :
    Handed f s b ↔ e.time.through s = true := by
  rw [handed_iff,entries,(earlierLists f st).2]
  simp only [List.mem_filter,direct_iff]
  constructor
  · rintro ⟨d,⟨u,v⟩,w⟩
    rw [noReplay g h p m q u w]
    exact v
  · exact fun a => ⟨e,⟨m,a⟩,q⟩

end Dogma.GrantDualTitle
