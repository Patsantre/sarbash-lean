import Dogma.SeriesProvenance
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates

def honors (p : Path) (x : Series.Entry) :=
  let w := x.history.pick .recorded
  decide (w=some .refund → p=.refund) && decide (w=some .repeatRegress → p=.repeatRegress)

def fitsBook (p : Path) (t : List Page) :=
  t.all fun a => a.2.course.all (honors p)

def Respects (i : Calendar.Input) (p : Path) (t : List Page) :=
  ∀ a ∈ t, ∀ x ∈ a.2.course, ∀ r : Path, r.pool=.excess →
    Origin.Paid x.history r ∨ Activated i a x r → r=p

theorem honored (p x) :
    honors p x=true ↔ ∀ r : Path, r.pool=.excess → x.history.pick .recorded=some r → r=p := by
  let w := x.history.pick .recorded
  have k : honors p x=true ↔
      (w=some .refund → p=.refund) ∧ (w=some .repeatRegress → p=.repeatRegress) := by
    simp only [honors,w,Bool.and_eq_true,decide_eq_true_eq]
  rw [k]
  constructor
  · rintro ⟨a,b⟩ r pool mark
    cases r <;> try contradiction
    · exact (a mark).symm
    · exact (b mark).symm
  exact fun a => ⟨fun h => (a .refund rfl h).symm,fun h => (a .repeatRegress rfl h).symm⟩

theorem fitsBook_iff (q u) (ok : Public.singlePlan q=.ok u)
    (p t) (mem : t ∈ u.schedules) : fitsBook p t=true ↔ Respects q.atDays p t := by
  simp only [fitsBook,List.all_eq_true,honored,Respects]
  constructor
  · intro f a m x h r pool used
    exact f _ m _ h r pool ((provenance _ _ ok _ mem _ m _ h r pool).2.1.mpr used)
  intro f a m x h r pool used
  exact f _ m _ h r pool ((provenance _ _ ok _ mem _ m _ h r pool).2.1.mp used)

structure Record where
  way : Path
  allocation : Example
  schedules : List (List Page)

inductive Rejection where
  | noUniform | unsupported | history (e : Resolution.Error) | incompatible

def filter (p : Path) (u : Award) :=
  let ts := u.schedules.filter (fitsBook p)
  if ts.isEmpty then Except.error Rejection.incompatible else .ok (Record.mk p u.allocation ts)

def committed (q : Request) : Except Rejection Record :=
  match q.uniform with
  | none => .error .noUniform
  | some p =>
    if p.pool≠.excess then .error .unsupported else
    match Public.singlePlan q with
    | .error e => .error (.history e)
    | .ok u => filter p u

theorem filter_iff (p u c) :
    filter p u=.ok c ↔ (u.schedules.filter (fitsBook p))≠[] ∧
      c=⟨p,u.allocation,u.schedules.filter (fitsBook p)⟩ := by
  unfold filter
  cases u.schedules.filter (fitsBook p) <;> simp [List.isEmpty,eq_comm]

theorem committed_iff (q c) :
    committed q=.ok c ↔ q.uniform=some c.way ∧ c.way.pool=.excess ∧ c.schedules≠[] ∧
      ∃ u, Public.singlePlan q=.ok u ∧ c.allocation=u.allocation ∧
      c.schedules=u.schedules.filter (fitsBook c.way) := by
  constructor
  · intro ok
    unfold committed at ok
    split at ok
    · contradiction
    rename_i p way
    split at ok
    · contradiction
    rename_i excess
    split at ok
    · contradiction
    rename_i u good
    obtain ⟨ne,rfl⟩ := (filter_iff ..).mp ok
    exact ⟨way,Classical.byContradiction excess,ne,u,good,rfl,rfl⟩
  rintro ⟨way,excess,ne,u,good,h,k⟩
  simp only [committed,way,excess,ne_eq,not_true_eq_false,if_false,good,filter_iff]
  rw [←k,←h]
  exact ⟨ne,rfl⟩

theorem path_iff (q c) (ok : committed q=.ok c) (t) :
    t ∈ c.schedules ↔ Feasible q t ∧ Respects q.atDays c.way t := by
  obtain ⟨_,_,_,u,h,_,eq⟩ := (committed_iff ..).mp ok
  rw [eq,List.mem_filter]
  constructor
  · rintro ⟨mem,m⟩
    exact ⟨(Public.singlePlan_iff ..).mp ⟨_,h,mem⟩,(fitsBook_iff _ _ h _ _ mem).mp m⟩
  rintro ⟨a,b⟩
  obtain ⟨v,success,mem⟩ := (Public.singlePlan_iff ..).mpr a
  cases Except.ok.inj (h.symm.trans success)
  exact ⟨mem,(fitsBook_iff _ _ h _ _ mem).mpr b⟩
end Dogma.Repeat.Slice.Resolution.Next
