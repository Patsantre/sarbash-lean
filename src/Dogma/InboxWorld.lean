import Dogma.InboxSeries
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated Aligned)
open Bundle.Standard (Mark marks fitsAt consistentAt)

variable {i : Integrated.Request} {s : Packet} {q : Question} {u : Answer}
  {z : Integrated.Report} {ys : List Rated} {b : Hearing} {k : Series.Version} {a : Series.Entry}



def Schedule (s : Packet) (q : Question) (z : Integrated.Report)
    (ys : List Rated) (k : Series.Version) :=
  let l := digest s.asOf ys
  ∃ hs, Series.inspect z (form q l)=.ok hs ∧ k.course.map Series.Entry.history=hs ∧
    Series.Consistent (form q l) k.course ∧
    k.available=Series.joint (form q l) k.course ∧
    ∀ a ∈ k.course, Respects s q l a

theorem schedule (i s q z u ys b k) : Accepted i s q z u ys b k ↔
    Record i s q z u ∧ full s=true ∧ Admissible s ys ∧ b=packetAt i s q ys ∧
    Schedule s q z ys k := by
  rw [accepted_iff]
  apply and_congr_right;intro hz
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  apply and_congr_right;intro e
  subst b
  rw [consistent_iff]
  constructor
  · rintro ⟨d,x,m,w⟩
    obtain ⟨z',r,p,c,h⟩ := (Public.series_iff ..).mp x
    have same := Except.ok.inj
      ((Integrated.graph.mpr ⟨r,p⟩).symm.trans (Integrated.graph.mpr ⟨hz.2.1,hz.2.2.1⟩))
    subst z'
    rw [h] at m
    obtain ⟨v,y,j⟩ := (Series.versions_iff ..).mp m
    exact ⟨_,c,v,y,j,fun a g =>
      (compatible _ _ _ _ (Series.memberValid _ _ y a g)).mp (w a g)⟩
  · rintro ⟨hs,c,v,y,j,w⟩
    exact ⟨⟨hs,Series.versions (form q (digest s.asOf ys)) hs⟩,
      (Public.series_iff ..).mpr ⟨z,hz.2.1,hz.2.2.1,c,rfl⟩,
      (Series.versions_iff ..).mpr ⟨v,y,j⟩,
      fun a g => (compatible _ _ _ _ (Series.memberValid _ _ y a g)).mpr (w a g)⟩

theorem previous (h : Accepted i s q z u ys b k) :
    ∃ d, Public.series i strict (form q b.letter)=.ok (.ok d) ∧ k ∈ d.readings := by
  obtain ⟨_,_,_,rfl,v⟩ := (accepted_iff ..).mp h
  obtain ⟨d,r,g,_⟩ := (consistent_iff ..).mp v
  exact ⟨d,r,g⟩

theorem sameBook (h : Accepted i s q z u ys b k) :
    ∃ π pick, Integrated.evaluate i strict=.ok z ∧ PlanCheck.Compatible z.answer π ∧
      PlanCheck.Across i.input z.answer π ∧ Integrated.Supports z.answer pick ∧
      duty z q.discharge=some u.duty ∧ Relevant i q.discharge u.duty s ∧
      k.course≠[] ∧ k.course.map Series.origin=q.costs.map Pair.Cost.source ∧
      q.costs.map Pair.Cost.source=Series.sources z u.duty ∧
      ∀ a ∈ k.course, a.history.e.obligation=u.duty ∧
        ∃ c ∈ q.costs, Pair.From z (Series.info (form q b.letter) c) a.history := by
  obtain ⟨d,r,m⟩ := previous h
  obtain ⟨o,π,p,debt,j,x,y,v,f,g,_,t,w⟩ := Public.oneSeries _ _ _ r
  obtain ⟨⟨_,rc,ps,req,rel,_⟩,_⟩ := (accepted_iff ..).mp h
  change Integrated.evaluate i strict=.ok o at j
  have eq := Except.ok.inj (j.symm.trans (Integrated.graph.mpr ⟨rc,ps⟩))
  subst o
  have g0 := (duty_iff ..).mpr req
  have eq0 := Option.some.inj (f.symm.trans g0)
  subst debt
  have mem := (Series.versions_iff ..).mpr ((w k).mp m)
  obtain ⟨d1,a,tags,n,e⟩ := Series.fromEntry _ _ _ _ t mem
  have eq1 := Option.some.inj (a.symm.trans g0)
  subst d1
  exact ⟨π,p,j,x,y,v,g0,rel,n,tags.trans g.symm,g,e⟩

theorem determined (h : Accepted i s q z u ys b k) (x : a ∈ k.course) :
    Extends a.history.e.file a.row.facts ∧
    MayClaim q.plan.notice a.row.facts a.row.rights ∧
    Grant s q b.letter a.row.rights (Hearing.rights s q b a) ∧
    assess a.history q.plan (Hearing.rights s q b a)=a.row.result ∧
    a.row.result≠.incompatible := by
  obtain ⟨_,_,_,rfl,_,_,_,y,_,w⟩ := (schedule ..).mp h
  obtain ⟨_,e,r,_⟩ := Series.memberValid _ _ y a x
  exact ⟨e,r,(narrow_iff ..).mp rfl,w a x⟩

theorem onceOnly (h : Accepted i s q z u ys b k)
    {a a' : Series.Entry} (p : a ∈ k.course) (r : a' ∈ k.course)
    (diff : Series.origin a ≠ Series.origin a') {m n : Model.Recourse}
    (x : m ∈ a.history.actual.payments) (y : n ∈ a'.history.actual.payments) :
    m.payment≠n.payment ∧ (q.unit=.together → m.path=n.path) := by
  obtain ⟨d,data,mem⟩ := previous h
  exact Public.sameActual _ _ _ _ data _ mem a a' p r diff m n x y

theorem shared (h : Accepted i s q z u ys b k) (p : Path) :
    p ∈ Hearing.active s q b k ↔
    ∀ x ∈ k.course, (∀ r, x.history.pick q.plan.election=some r → r=p) ∧
      ((p=.refund ∧ (Hearing.rights s q b x).refund=true) ∨
       (p=.repeatRegress ∧ (Hearing.rights s q b x).regress=true)) := by
  obtain ⟨d,t,hk⟩ := previous h
  obtain ⟨ne,_,_,whole⟩ := Public.noEmpty _ _ _ _ t k hk
  rw [Hearing.active,List.mem_filter,whole]
  constructor
  · rintro ⟨r,g⟩ x j
    obtain ⟨l,⟨rfl,z⟩|⟨rfl,z⟩⟩ := r x j
    · exact ⟨l,Or.inl ⟨rfl,Bool.and_eq_true _ _ |>.mpr ⟨z,g⟩⟩⟩
    · exact ⟨l,Or.inr ⟨rfl,Bool.and_eq_true _ _ |>.mpr ⟨z,g⟩⟩⟩
  · intro y
    have go : ∀ x ∈ k.course, Series.Available (form q b.letter) x p ∧
        covers (gate s q b.letter) p=true := by
      intro x g
      obtain ⟨l,⟨rfl,z⟩|⟨rfl,z⟩⟩ := y x g
      · simp only [Hearing.rights,narrow,Bool.and_eq_true] at z
        exact ⟨⟨l,Or.inl ⟨rfl,z.1⟩⟩,z.2⟩
      · simp only [Hearing.rights,narrow,Bool.and_eq_true] at z
        exact ⟨⟨l,Or.inr ⟨rfl,z.1⟩⟩,z.2⟩
    refine ⟨fun x g => (go x g).1,?_⟩
    cases e : k.course with
    | nil => contradiction
    | cons x xs => exact (go x (by simp [e])).2


end Dogma.Repeat.Immediate.SeriesLink.Inbox
