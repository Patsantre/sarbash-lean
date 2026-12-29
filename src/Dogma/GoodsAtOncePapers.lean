import Dogma.GoodsAtOnceBridge




set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Dogma.Plural.GoodsAtOnce.Papers
open Active HolderCoincidence

structure Document where
  number : Key
  transfer : Wire
  identified : Evidence
  deriving Repr, DecidableEq



def verified (ds : List Document) := ds.all fun d =>
  d.identified == .yes && ds.all fun u =>
    decide ((d.number = u.number ∨ d.transfer.uid = u.transfer.uid) → d.transfer = u.transfer)

def Verified (ds : List Document) :=
  ∀ d ∈ ds, d.identified = .yes ∧ ∀ u ∈ ds,
    d.number = u.number ∨ d.transfer.uid = u.transfer.uid → d.transfer = u.transfer

theorem verified_iff (ds) : verified ds = true ↔ Verified ds := by
  simp only [verified,Verified,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]



def collect (seen : List Key) : List Document → List Wire
  | [] => []
  | d :: ds => if d.transfer.uid ∈ seen then collect seen ds
    else d.transfer :: collect (d.transfer.uid :: seen) ds

def events (ds : List Document) := collect [] ds

theorem keys (ds seen k) : k ∈ (collect seen ds).map Item.uid ↔
    k ∉ seen ∧ ∃ d ∈ ds, d.transfer.uid = k := by
  induction ds generalizing seen with
  | nil => simp [collect]
  | cons d ds ih =>
    by_cases e : d.transfer.uid = k
    · subst k
      by_cases m : d.transfer.uid ∈ seen <;> simp [collect,m,ih]
    have ne := Ne.symm e
    by_cases m : d.transfer.uid ∈ seen <;> simp [collect,m,ih,e,ne]

theorem once (ds : List Document) : Exact.Fresh (events ds) := by
  suffices ∀ seen, Exact.Fresh (collect seen ds) from this []
  intro seen
  induction ds generalizing seen with
  | nil => exact .nil
  | cons d ds ih =>
    rw [collect]
    split
    · exact ih _
    exact .cons (fun k => ((keys ..).mp k).1 (.head _)) (ih _)

private theorem provenance {seen ds w} (m : w ∈ collect seen ds) :
    ∃ d ∈ ds, d.transfer = w := by
  induction ds generalizing seen with
  | nil => cases m
  | cons d ds ih =>
    rw [collect] at m
    split at m
    · obtain ⟨u,i,e⟩ := ih m
      exact ⟨u,.tail _ i,e⟩
    rcases List.mem_cons.mp m with rfl|a
    · exact ⟨d,.head _,rfl⟩
    obtain ⟨u,i,e⟩ := ih a
    exact ⟨u,.tail _ i,e⟩

theorem events_iff {ds} (v : Verified ds) (w) :
    w ∈ events ds ↔ ∃ d ∈ ds, d.transfer = w := by
  refine ⟨provenance,?_⟩
  rintro ⟨d,i,rfl⟩
  have key := (keys ds [] d.transfer.uid).mpr ⟨by simp,d,i,rfl⟩
  obtain ⟨x,m,e⟩ := List.mem_map.mp key
  obtain ⟨u,k,rfl⟩ := provenance m
  exact ((v u k).2 d i (.inr e)) ▸ m

theorem copy {ds : List Document} {d : Document} (m : d ∈ ds) (x : Document)
    (same : x.transfer.uid = d.transfer.uid) : events (ds ++ [x]) = events ds := by
  suffices ∀ seen, x.transfer.uid ∈ seen ∨ d ∈ ds →
      collect seen (ds ++ [x]) = collect seen ds from this [] (.inr m)
  clear m
  induction ds with
  | nil =>
    intro seen h
    simp at h
    simp [collect,h]
  | cons u ds ih =>
    intro seen h
    rw [List.cons_append,collect,collect]
    split
    · rename_i old
      apply ih
      rcases h with k|k
      · exact .inl k
      rcases List.mem_cons.mp k with rfl|k
      · exact .inl (same.symm ▸ old)
      exact .inr k
    congr 1
    apply ih
    rcases h with k|k
    · exact .inl (.tail _ k)
    rcases List.mem_cons.mp k with rfl|k
    · exact .inl (List.mem_cons.mpr (.inl same))
    exact .inr k



def Matches (i : Input) (ds : List Document) :=
  Verified ds ∧ (i.r.x.cash = [] ∨ i.r.x.cash = events ds)

def receive (i : Input) (ds : List Document) :=
  if verified ds && decide (i.r.x.cash = [] ∨ i.r.x.cash = events ds) then
    some (withRows i (events ds)) else none

def submit (i : Input) (ds : List Document) := (receive i ds).bind run

theorem receive_iff (i ds j) :
    receive i ds = some j ↔ Matches i ds ∧ j = withRows i (events ds) := by
  rw [receive,ite_some_none_eq_some,Bool.and_eq_true,verified_iff,decide_eq_true_eq,eq_comm (a:=withRows ..)]
  rfl

theorem submit_iff (i ds z) : submit i ds = some z ↔
    Matches i ds ∧ let j := withRows i (events ds)
      Exact.Dated j.b ∧ Conditions j.review ∧ (∃ ys, Within (rows j.r) ys) ∧
      ∀ ys, Within (rows j.r) ys → OnOrder j ys z := by
  simp only [submit,Option.bind_eq_some,receive_iff,allOrders]
  exact ⟨fun ⟨_,⟨h,rfl⟩,g⟩ => ⟨h,g⟩,fun ⟨h,g⟩ => ⟨_,⟨h,rfl⟩,g⟩⟩

theorem noDouble {i ds d x} (v : Verified (ds ++ [x])) (m : d ∈ ds)
    (same : x.transfer.uid = d.transfer.uid) :
    receive i (ds ++ [x]) = receive i ds ∧ submit i (ds ++ [x]) = submit i ds := by
  have small : Verified ds := by
    intro a k
    have h := v a (Joint.append.mpr (.inl k))
    exact ⟨h.1,fun u l => h.2 u (Joint.append.mpr (.inl l))⟩
  have e : receive i (ds ++ [x]) = receive i ds := by
    simp only [receive,(verified_iff _).mpr v,(verified_iff _).mpr small,copy m x same]
  exact ⟨e,by rw [submit,submit,e]⟩

theorem conflict {ds d u} (m : d ∈ ds) (n : u ∈ ds)
    (id : d.number = u.number ∨ d.transfer.uid = u.transfer.uid)
    (bad : d.transfer ≠ u.transfer) (i) : receive i ds = none := by
  have no : ¬Verified ds := fun v => bad ((v d m).2 u n id)
  simp [receive,verified_iff,no]



theorem submit_none_iff (i ds) : submit i ds = none ↔
    ¬ Matches i ds ∨ (Matches i ds ∧ run (withRows i (events ds)) = none) := by
  by_cases ok : Matches i ds
  · rw [submit,(receive_iff ..).mpr ⟨ok,rfl⟩]
    simp [ok]
  have bad : receive i ds = none := by
    cases e : receive i ds with
    | none => rfl
    | some _ => exact (ok ((receive_iff ..).mp e).1).elim
  simp [submit,bad,ok]

end Dogma.Plural.GoodsAtOnce.Papers
