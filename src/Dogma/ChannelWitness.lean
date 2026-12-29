import Dogma.ChannelScope
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 15000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)

variable {i : Integrated.Request} {s : Packet} {q : Question} {z : Integrated.Report}
  {u : Answer} {b : Hearing} {ys : List Rated} {k : Series.Version}



def minimal (s : Packet) : Packet :=
  {s with sent:={s.sent with exhaustive:=.yes},delivered:={s.delivered with exhaustive:=.yes}}

theorem sameGate (s q l) : gate (minimal s) q l=gate s q l := by
  unfold gate missed
  cases q.plan.notice.trigger <;> rfl

theorem sameAccepts (s q b) : Hearing.accepts (minimal s) q b=Hearing.accepts s q b := by
  simp only [Hearing.accepts,sameGate]

theorem sameRun (s q z ys k) : Schedule (minimal s) q z ys k ↔ Schedule s q z ys k := by
  simp only [Schedule,Respects,sameGate]
  exact Iff.rfl

theorem baseline (g : Record i s q z u) :
    Record i (minimal s) q z (answer u.duty (minimal s)) :=
  ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,rfl⟩

theorem witness (m : Case i s q z u ys b k) :
    Accepted i (minimal s) q z (answer u.duty (minimal s)) ys b k := by
  rw [accepted_iff,sameAccepts]
  exact ⟨baseline m.1,rfl,m.2.2.1,m.2.2.2.1,m.2.2.2.2⟩

theorem schedule_iff (i s q z u ys b k) :
    Case i s q z u ys b k ↔
      Record i s q z u ∧ Enough s q ∧ Admissible s ys ∧ b=packetAt i s q ys ∧
      Schedule s q z ys k := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
      (sameRun ..).mp ((schedule ..).mp (witness h)).2.2.2.2⟩
  · rintro ⟨g,p,l,w,t⟩
    have a : Accepted i (minimal s) q z (answer u.duty (minimal s)) ys b k :=
      (schedule ..).mpr ⟨baseline g,rfl,l,w,(sameRun ..).mpr t⟩
    rw [accepted_iff,sameAccepts] at a
    exact ⟨g,p,l,w,a.2.2.2.2⟩

theorem real (m : Case i s q z u ys b k) :
    Integrated.evaluate i strict=.ok z ∧
    (∃ π, PlanCheck.Compatible z.answer π ∧ PlanCheck.Across i.input z.answer π) ∧
    docket i q.discharge s=.ok u ∧
    k.course≠[] ∧ k.course.map Series.origin=Series.sources z u.duty ∧
    inventory i q.discharge=.ok (k.course.map replay) := by
  obtain ⟨_,_,e,a,c,_,_,_,n,j,t,_⟩ := sameBook (witness m)
  have g := m.1
  have r : docket i q.discharge s=.ok u := by
    rw [records,checked]
    exact ⟨z,u.duty,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2⟩
  exact ⟨e,⟨_,a,c⟩,r,n,j.trans t,projected (witness m)⟩

theorem old (i s q u t) (h : full s=true) :
    (∃ ts, (examine i s q).2=.ok (u,.ok ts) ∧ t ∈ ts) ↔
      ∃ ts, (review i s q).2=.ok (u,.ok ts) ∧ t ∈ ts.map keep := by
  rw [criterion]
  constructor
  · rintro ⟨z,ys,b,k,⟨r,_,a,w,v⟩,rfl⟩
    have e : Accepted i s q z u ys b k := (accepted_iff ..).mpr ⟨r,h,a,w,v⟩
    obtain ⟨ts,g,m⟩ := (graph i s q u _).mpr ⟨z,ys,b,k,e,rfl⟩
    exact ⟨ts,g,List.mem_map.mpr ⟨_,m,rfl⟩⟩
  · rintro ⟨ts,a,m⟩
    obtain ⟨x,d,rfl⟩ := List.mem_map.mp m
    obtain ⟨z,ys,b,k,e,rfl⟩ := (graph ..).mp ⟨ts,a,d⟩
    obtain ⟨r,g,j,p,w⟩ := (accepted_iff ..).mp e
    exact ⟨z,ys,b,k,⟨r,Or.inl g,j,p,w⟩,rfl⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
