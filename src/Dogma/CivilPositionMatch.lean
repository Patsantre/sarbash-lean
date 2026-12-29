import Dogma.CivilPosition



set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.ExchangeTime.Linked.CivilTerm.Action.Ordinal
open Timing Timing.Civil
open Ranked (History Size clause)

theorem samePrefix {xs ys us vs : History} {e : Item Delivery}
    (valid : Trace.Admissible (xs ++ e::ys))
    (h : xs ++ e::ys = us ++ e::vs) : xs = us := by
  induction xs generalizing us with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      cases valid with
      | cons _ _ _ z => exact ((z _ (List.mem_append_of_mem_right _ (List.mem_cons_self ..))).1 rfl).elim
  | cons x xs ih =>
    cases valid with
    | cons _ _ ok z =>
      cases us with
      | nil =>
        simp only [List.cons_append,List.nil_append,List.cons.injEq] at h
        exact ((z e (List.mem_append_of_mem_right _ (List.mem_cons_self ..))).1 (congrArg Item.uid h.1)).elim
      | cons u us =>
        simp only [List.cons_append,List.cons.injEq] at h
        rw [h.1,ih ok h.2]

theorem sizes (a t s) (xs : History) :
    (xs.filter (hit a t (clause s))).length ≤ (xs.filter (direct a t)).length ∧
    ((xs.filter (hit a t (clause s))).length = (xs.filter (direct a t)).length ↔
      ∀ e ∈ xs, Paid a t e → SizeFits a s e) := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨le,eq⟩ := ih
    by_cases m : Paid a t e
    · have g := (direct_iff ..).mpr m
      by_cases n : SizeFits a s e
      · have c := (hit_iff ..).mpr ((both ..).mpr ⟨m,n⟩)
        simp [c,g,m,n,le,eq,List.forall_mem_cons]
      have c := Bool.eq_false_iff.mpr (mt ((hit_iff ..).trans (both a t s e)).mp (fun h => n h.2))
      simp [List.filter,c,g,m,n,List.forall_mem_cons]
      omega
    have c := Bool.eq_false_iff.mpr (mt ((hit_iff ..).trans (both a t s e)).mp (fun h => m h.1))
    have g := Bool.eq_false_iff.mpr (mt (direct_iff ..).mp m)
    simp [List.filter,c,g,m,le,eq,List.forall_mem_cons]

def Earlier (a t s e) :=
  ∀ xs ys, tape (journal a) t=xs ++ e::ys → ∀ p ∈ xs, Paid a t p → SizeFits a s p

theorem same_iff {a t o v s n e r} (h : date a t o v s n=some (some ⟨e,r⟩)) :
    Ranked.date a t o v s n=some (some ⟨e,r⟩) ↔ Earlier a t s e := by
  obtain ⟨ok,⟨⟨xs,ys,l,m,q⟩,g⟩,u⟩ := (date_iff ..).mp h
  have valid : Trace.Admissible (xs ++ e::ys) := by
    rw [← l]
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,tr,_⟩,_⟩ := ok
    exact tr
  rw [Ranked.date_iff,and_iff_right ok,and_iff_left u]
  constructor
  · rintro ⟨as_,bs,w,_,y⟩
    have b := (Ranked.count_iff ..).mp y
    have c := samePrefix valid (l.symm.trans w)
    intro us vs f
    rw [← c] at b
    rw [← samePrefix valid (l.symm.trans f)]
    exact (sizes ..).2.mp (b.trans q.symm)
  intro p
  exact ⟨xs,ys,l,(both ..).mpr ⟨m,g⟩,
    (Ranked.count_iff ..).mpr (((sizes ..).2.mpr (p xs ys l)).trans q)⟩

inductive Reading where
  | before
  | after
  deriving Repr, DecidableEq

def applyReading (a : Agreement) (t : Moment) (o : Day) (v : ShortMonth) (s : Size) (n : Nat) : Reading → Option (Option Outcome)
  | .before => date a t o v s n
  | .after => Ranked.date a t o v s n

def common (a t o v s n) := CommonReading.ask [.before,.after] (applyReading a t o v s n)

theorem common_iff (a t o v s n e r) :
    common a t o v s n=.one (some ⟨e,r⟩) ↔
    Ready a t o ∧ Starts a t s n e ∧ finish o v e.time a.count a.unit=r ∧ Earlier a t s e := by
  rw [common,CommonReading.one]
  have ne : ∃ u, u∈[Reading.before,.after] := ⟨_,List.mem_cons_self ..⟩
  rw [and_iff_right ne]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,applyReading]
  constructor
  · rintro ⟨x,y⟩
    obtain ⟨k,b,d⟩ := (date_iff ..).mp x
    exact ⟨k,b,d,(same_iff x).mp y⟩
  rintro ⟨k,b,d,g⟩
  have h := (date_iff ..).mpr ⟨k,b,d⟩
  exact ⟨h,(same_iff h).mpr g⟩

end Dogma.ExchangeTime.Linked.CivilTerm.Action.Ordinal
