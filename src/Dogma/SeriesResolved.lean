import Dogma.SeriesResolution
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Slice.Resolution
open Life Life.Ledger Revision Integrated Common Series Series.Dates

def Feasible (q : Request) (t : List Page) : Prop :=
  let i := q.atDays
  Calendar.Scoped q.sources i ∧ Calendar.Valid i ∧
  Calendar.Coherent i (Calendar.dates i) t ∧ Calendar.CanUse i q.uniform t ∧
  ∃ z d a x, Integrated.Recorded i.source z ∧ z.passes strict=true ∧
    Series.view z i.file=.ok d ∧ Records z i.file d a ∧
    Wanted q.method (Slice.inspect q.order a) x

theorem feasible_iff (q t) :
    (∃ u, permitted q=.ok u ∧ t ∈ u.schedules) ↔ Feasible q t := by
  constructor
  · rintro ⟨u,ok,mem⟩
    obtain ⟨scope,base,c,valid,_⟩ := (permitted_iff ..).mp ok
    obtain ⟨aligned,path⟩ := (schedules_iff _ _ ok _).mp mem
    obtain ⟨z,recorded,passed,d,tb,info,eq⟩ := (Public.slices_iff ..).mp base
    rw [←eq] at c
    have bound := (counted _ _ _ _ info d).1
    exact ⟨scope,valid,aligned,path,z,u.result,tb,u.allocation,recorded,passed,d,info,
      chosen _ _ _ _ bound c⟩
  rintro ⟨scope,valid,aligned,path,z,d,a,x,recorded,passed,h,info,wanted⟩
  have bound := (counted _ _ _ _ info h).1
  obtain ⟨w,sel⟩ := (someSchedule a q.order q.method bound).mpr ⟨x,wanted⟩
  have mem : t ∈ Schedules q :=
    List.mem_filter.mpr ⟨(Calendar.all_iff ..).mpr aligned,
      (Calendar.meets_iff _ _ valid aligned _).mpr path⟩
  refine ⟨⟨d,Slice.inspect q.order a,w,Schedules q⟩,(permitted_iff ..).mpr ?_,mem⟩
  exact ⟨scope,(Public.slices_iff ..).mpr ⟨z,recorded,passed,h,a,info,rfl⟩,sel,valid,
    fun e => by rw [e] at mem;contradiction,rfl⟩

theorem nonempty (q u) (ok : permitted q=.ok u) :
    u.schedules≠[] ∧ u.result.readings≠[] ∧
    Wanted q.method u.amounts u.allocation ∧
    ∃ n, u.allocation.state=.fits n ∧
      ∀ t ∈ u.schedules, ∃ v ∈ u.result.readings, (Calendar.last q.atDays,v) ∈ t ∧
        nowPaid v.course+n≤u.allocation.securedMoney ∧
        Series.limits v.course+n=u.allocation.securedMoney := by
  obtain ⟨_,base,pick,valid,ne,eq⟩ := (permitted_iff ..).mp ok
  have list : u.schedules≠[] := by rw [eq];exact ne
  have result := Public.unchangedSeries _ _ _ _ _ _ base
  obtain ⟨z,_,_,view,t,proof,ht⟩ := (Public.slices_iff ..).mp base
  have marked := (counted _ _ _ _ proof view).1
  have correct : Wanted q.method u.amounts u.allocation := by
    rw [←ht] at pick ⊢
    exact chosen _ _ _ _ marked pick
  let n := u.allocation.securedMoney-u.amounts.ledger.repeated
  have enough := correct.2.1
  have qty : u.allocation.state=.fits n :=
    (room_iff _ _ _ correct.1).mpr (Nat.add_sub_of_le enough)
  have final (s) (h : s ∈ u.schedules) :
      ∃ v ∈ u.result.readings, (Calendar.last q.atDays,v) ∈ s := by
    have full := ((schedules_iff _ _ ok _).mp h).1
    have complete := Calendar.whole _ _ valid ((Calendar.all_iff ..).mpr full)
    obtain ⟨v,p⟩ := (complete.1 _).mpr ⟨valid.1,Nat.le_refl _⟩
    obtain ⟨a,m,k⟩ := complete.2.1 _ p
    change Calendar.daily q.atDays (Calendar.last q.atDays)=_ at m
    rw [Calendar.endDay _ valid,result] at m
    cases m
    exact ⟨v,k,p⟩
  have existsReading : u.result.readings≠[] := by
    cases h : u.schedules with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨v,k,_⟩ := final s (by rw [h];exact List.mem_cons_self ..)
      intro e;rw [e] at k;contradiction
  refine ⟨list,existsReading,correct,n,qty,?_⟩
  intro s h
  obtain ⟨v,k,p⟩ := final _ h
  exact ⟨v,k,p,(Public.fixedCap _ _ _ _ _ _ base).2 _ k _ correct.1 n qty⟩

end Dogma.Repeat.Slice.Resolution

namespace Dogma.Public
open Life Life.Ledger Revision Integrated Repeat Slice.Resolution
def singlePlan (q : Slice.Resolution.Request) := permitted q

theorem singlePlan_iff (q t) :
    (∃ u, singlePlan q=.ok u ∧ t ∈ u.schedules) ↔ Slice.Resolution.Feasible q t :=
  feasible_iff ..
end Dogma.Public
