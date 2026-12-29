import Dogma.SeriesExtensionRun
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates




def Selected (q : Request) (p : Path) (x : Example) (t : List Page) :=
  let i := q.atDays
  q.uniform=some p ∧ p.pool=.excess ∧ Respects i p t ∧
  Calendar.Scoped q.sources i ∧ Calendar.Valid i ∧
  Calendar.Coherent i (Calendar.dates i) t ∧ Calendar.CanUse i q.uniform t ∧
  ∃ z d a, Integrated.Recorded i.source z ∧ z.passes strict=true ∧
    Series.view z i.file=.ok d ∧ Records z i.file d a ∧
    Slice.candidate q.method (Slice.inspect q.order a)=some x ∧
    Wanted q.method (Slice.inspect q.order a) x

theorem selected_iff (q p x t) :
    (∃ c, committed q=.ok c ∧ c.way=p ∧ c.allocation=x ∧ t ∈ c.schedules) ↔
      Selected q p x t := by
  constructor
  · rintro ⟨c,ok,rfl,rfl,mem⟩
    obtain ⟨uni,extra,_,u,h,eq,ls⟩ := (committed_iff ..).mp ok
    have law := ((path_iff _ _ ok _).mp mem).2
    rw [ls] at mem
    obtain ⟨coh,path⟩ := (schedules_iff _ _ h _).mp (List.mem_filter.mp mem).1
    obtain ⟨frame,source,take,v,_⟩ := (permitted_iff ..).mp h
    obtain ⟨z,r,k,d,a,data,ident⟩ := (Public.slices_iff ..).mp source
    rw [←eq,←ident] at take
    have bound := (counted _ _ _ _ data d).1
    exact ⟨uni,extra,law,frame,v,coh,path,z,u.result,a,r,k,d,data,
      ((Slice.picked ..).mp take).1,Slice.chosen _ _ _ _ bound take⟩
  rintro ⟨uni,extra,law,frame,v,coh,path,z,d,a,r,k,s,data,choice,good⟩
  have take := (Slice.picked ..).mpr ⟨choice,(canPay _ _ good.1).mpr good.2.1⟩
  have m : t ∈ Schedules q :=
    List.mem_filter.mpr ⟨(Calendar.all_iff ..).mpr coh,
      (Calendar.meets_iff _ _ v coh _).mpr path⟩
  let u := Award.mk d (Slice.inspect q.order a) x (Schedules q)
  have proof : Public.singlePlan q=.ok u := (permitted_iff ..).mpr
    ⟨frame,(Public.slices_iff ..).mpr ⟨z,r,k,s,a,data,rfl⟩,take,v,
     fun e => by rw [e] at m;contradiction,rfl⟩
  have mem : t ∈ u.schedules.filter (fitsBook p) :=
    List.mem_filter.mpr ⟨m,(fitsBook_iff _ _ proof _ _ m).mpr law⟩
  exact ⟨⟨p,x,_⟩,(committed_iff ..).mpr
    ⟨uni,extra,fun e => by change u.schedules.filter (fitsBook p)=[] at e;rw [e] at mem;contradiction,
      u,proof,rfl,rfl⟩,rfl,rfl,mem⟩

def CanContinue (q : Request) (b : Batch) (p : Path) (x : Example) (a c : List Page) :=
  Fresh q.atDays p b ∧ Selected q p x a ∧ Selected (appended q b) p x c ∧
  Continuation q.atDays p b a c

theorem extension_iff (q b p x a c) :
    (∃ z, Public.tryRepayment q b=.ok z ∧ z.path=p ∧ z.allocation=x ∧ (a,c) ∈ z.histories) ↔
    CanContinue q b p x a c := by
  constructor
  · rintro ⟨z,h,rfl,rfl,mem⟩
    obtain ⟨u,v,src,fresh,dest,eq,_,rfl⟩ := (attempt_iff ..).mp h
    obtain ⟨ma,mb,align⟩ := (connected_iff ..).mp mem
    exact ⟨fresh,(selected_iff ..).mp ⟨_,src,rfl,rfl,ma⟩,
      (selected_iff ..).mp ⟨_,dest,(samePath _ _ _ _ src dest).symm,eq.symm,mb⟩,align⟩
  rintro ⟨fresh,first,last,align⟩
  obtain ⟨u,src,rfl,rfl,ma⟩ := (selected_iff ..).mpr first
  obtain ⟨v,dest,_,eq,mb⟩ := (selected_iff ..).mpr last
  have mem := (connected_iff q.atDays b u v a c).mpr ⟨ma,mb,align⟩
  exact ⟨⟨u.way,u.allocation,connected q.atDays b u v⟩,
    (attempt_iff ..).mpr ⟨u,v,src,fresh,dest,eq.symm,
      fun e => by rw [e] at mem;contradiction,rfl⟩,rfl,rfl,mem⟩
end Dogma.Repeat.Slice.Resolution.Next
