import Dogma.ImmediateAmount
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Dogma.Repeat.Immediate.SeriesLink.ReturnToDebtor
open Life Life.Ledger Mixed Revision Integrated Common

structure Sheet where
  route : Table
  details : List View
  deriving DecidableEq, Repr

def showSheet (s : Packet) (q : Question) (b : Hearing) (k : Series.Version) :=
  Sheet.mk (describe s q b k) (k.course.map (view s q b))

def report (i : Integrated.Request) (s : Packet) (q : Question) :=
  (consult i s q).map fun t => (t.1,t.2.bind fun b =>
    (Hearing.accepts s q b).map (showSheet s q b))

theorem graph (i s q u t) :
    (∃ ts, report i s q=.ok (u,ts) ∧ t ∈ ts) ↔
      ∃ b k, Admitted i s q u b k ∧ showSheet s q b k=t := by
  constructor
  · rintro ⟨ts,h,p⟩
    cases g : consult i s q with
    | error => simp [report,g,Except.map] at h
    | ok x =>
      obtain ⟨u,bs⟩ := x
      simp only [report,g,Except.map,Except.ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp only [Joint.collect,List.mem_map] at p
      obtain ⟨b,a,k,m,rfl⟩ := p
      exact ⟨b,k,⟨⟨bs,g,a⟩,m⟩,rfl⟩
  · rintro ⟨b,k,⟨⟨bs,g,a⟩,m⟩,rfl⟩
    refine ⟨bs.bind (fun b => (Hearing.accepts s q b).map (showSheet s q b)),by simp [report,g,Except.map],?_⟩
    simp only [Joint.collect,List.mem_map]
    exact ⟨b,a,k,m,rfl⟩

theorem previous (i s q u t) :
    (∃ xs, inquire i s q=.ok (u,xs) ∧ t ∈ xs) ↔
    ∃ ys y, report i s q=.ok (u,ys) ∧ y ∈ ys ∧ y.route=t := by
  rw [reported]
  constructor
  · rintro ⟨b,k,h,rfl⟩
    obtain ⟨ys,g,f⟩ := (graph i s q u (showSheet s q b k)).mpr ⟨b,k,h,rfl⟩
    exact ⟨ys,_,g,f,rfl⟩
  · rintro ⟨ys,y,g,f,rfl⟩
    obtain ⟨b,k,h,rfl⟩ := (graph ..).mp ⟨ys,g,f⟩
    exact ⟨b,k,h,rfl⟩

variable {i : Integrated.Request} {s : Packet} {q : Question} {u : Answer}
  {t : Sheet} {ts : List Sheet}

theorem compatible (g : report i s q=.ok (u,ts)) (p : t ∈ ts) :
    t.details≠[] ∧ t.details.map View.event=t.route.entries ∧
      ∃ z π, Integrated.evaluate i strict=.ok z ∧ PlanCheck.Compatible z.answer π ∧
        PlanCheck.Across i.input z.answer π ∧
        t.details.map (fun x => x.event.source)=Series.sources z u.duty := by
  obtain ⟨b,k,h,rfl⟩ := (graph ..).mp ⟨_,g,p⟩
  obtain ⟨z,π,_,ev,c,j,_,_,_,nonempty,orders,sources,_⟩ := whole h
  refine ⟨?_,?_,z,π,ev,c,j,?_⟩
  · cases f : k.course with
    | nil => exact False.elim (nonempty f)
    | cons => simp [showSheet,f]
  · simp only [showSheet,List.map_map,describe];rfl
  · simp only [showSheet,List.map_map]; exact orders.trans sources

theorem public_iff (g : report i s q=.ok (u,ts)) (p : t ∈ ts)
    {x} (m : x ∈ t.details) (d c n r) :
    x.event.decision=.due d c n r ↔ claim x q.plan.trigger d c n r := by
  obtain ⟨b,k,h,rfl⟩ := (graph ..).mp ⟨_,g,p⟩
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  exact exactClaim h j d c n r

theorem exists_iff (g : report i s q=.ok (u,ts)) (origin d c n r) :
    (∃ t ∈ ts, ∃ x ∈ t.details, x.event.source=origin ∧ x.event.decision=.due d c n r) ↔
      ∃ b k a, Admitted i s q u b k ∧ a ∈ k.course ∧ Series.origin a=origin ∧
        claim (view s q b a) q.plan.trigger d c n r := by
  constructor
  · rintro ⟨t,p,x,m,j,e⟩
    obtain ⟨b,k,h,rfl⟩ := (graph ..).mp ⟨_,g,p⟩
    obtain ⟨a,w,rfl⟩ := List.mem_map.mp m
    exact ⟨b,k,a,h,w,j,(exactClaim h w ..).mp e⟩
  · rintro ⟨b,k,a,h,w,j,r⟩
    obtain ⟨ys,k₁,k₂⟩ := (graph i s q u (showSheet s q b k)).mpr ⟨b,k,h,rfl⟩
    have eq := (Prod.mk.inj (Except.ok.inj (k₁.symm.trans g))).2
    subst ys
    exact ⟨_,k₂,_,List.mem_map.mpr ⟨a,w,rfl⟩,j,(exactClaim h w ..).mpr r⟩
end Dogma.Repeat.Immediate.SeriesLink.ReturnToDebtor
