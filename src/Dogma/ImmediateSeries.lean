import Dogma.ImmediateSession
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 30000
namespace Dogma.Repeat.Immediate.SeriesLink
open Life Life.Ledger Mixed Revision Integrated Common



structure Admitted (i : Integrated.Request) (s : Packet) (q : Question) (u : Answer)
    (b : Hearing) (k : Series.Version) : Prop where
  listed : ∃ bs, consult i s q=.ok (u,bs) ∧ b ∈ bs
  valid : k ∈ Hearing.accepts s q b

variable {i : Integrated.Request} {s : Packet} {q : Question} {u : Answer}
  {b : Hearing} {k : Series.Version}

theorem listed_iff (i s q u b k) :
    Admitted i s q u b k ↔ OneCut i s ∧ docket i q.discharge s=.ok u ∧
      Possible s b.letter ∧ b.ledger=Public.series i strict (form q b.letter) ∧
      k ∈ Hearing.accepts s q b := by
  constructor
  · rintro ⟨⟨bs,g,mem⟩,t⟩
    have e := (consult_iff ..).mp g
    have h := (hearings g b).mp mem
    exact ⟨e.1,e.2.1,h.1,h.2,t⟩
  · rintro ⟨a,h,x,y,p⟩
    obtain ⟨ls,e,_⟩ := (letters_iff ..).mpr x
    have g := (consult_iff ..).mpr ⟨a,h,ls,e,rfl⟩
    exact ⟨⟨_,g,(hearings g b).mpr ⟨x,y⟩⟩,p⟩

theorem old (h : Admitted i s q u b k) :
    ∃ d, Public.series i strict (form q b.letter)=.ok (.ok d) ∧ k ∈ d.readings := by
  obtain ⟨d,r,y,_⟩ := (consistent_iff ..).mp h.valid
  rw [((listed_iff ..).mp h).2.2.2.1] at r
  exact ⟨d,r,y⟩

theorem consistent (h : Admitted i s q u b k) :
    Series.Consistent (form q b.letter) k.course ∧
      ∀ a ∈ k.course, Respects s q b.letter a := by
  obtain ⟨bs,g,p⟩ := h.listed
  obtain ⟨_,_,_,_,_,_,m,_,c⟩ := (path_iff g p k).mp h.valid
  exact ⟨m,c⟩

theorem whole (h : Admitted i s q u b k) :
    ∃ z π pick,
      Integrated.evaluate i strict=.ok z ∧ PlanCheck.Compatible z.answer π ∧
      PlanCheck.Across i.input z.answer π ∧ Integrated.Supports z.answer pick ∧
      duty z q.discharge=some u.duty ∧ Relevant i q.discharge u.duty s ∧
      k.course≠[] ∧ k.course.map Series.origin=q.costs.map Pair.Cost.source ∧
      q.costs.map Pair.Cost.source=Series.sources z u.duty ∧
      ∀ a ∈ k.course, a.history.e.obligation=u.duty ∧
        ∃ c ∈ q.costs, Pair.From z (Series.info (form q b.letter) c) a.history := by
  obtain ⟨d,r,m⟩ := old h
  obtain ⟨z,π,p,debt,j,x,y,v,f,g,_,t,_⟩ := Public.oneSeries _ _ _ r
  change Integrated.evaluate i strict=.ok z at j
  obtain ⟨d0,dd,rc,ps,req,rel,rfl⟩ :=
    (checked ..).mp ((records ..).mp ((listed_iff ..).mp h).2.1)
  have same : d0=z := Except.ok.inj ((Integrated.graph.mpr ⟨rc,ps⟩).symm.trans j)
  subst d0
  have g0 := (duty_iff ..).mpr req
  have eq : debt=dd := Option.some.inj (f.symm.trans g0)
  subst debt
  have v0 := (Public.series_iff ..).mp r
  obtain ⟨z',r',p',m',l⟩ := v0
  have same' : z'=z := Except.ok.inj ((Integrated.graph.mpr ⟨r',p'⟩).symm.trans j)
  subst z'
  rw [l] at m
  obtain ⟨d1,a,tags,n,e⟩ := Series.fromEntry _ _ _ _ t m
  have eq0 : d1=dd := Option.some.inj (a.symm.trans g0)
  subst d1
  exact ⟨z,π,p,j,x,y,v,g0,rel,n,tags.trans g.symm,g,e⟩

theorem remembers (h : Admitted i s q u b k)
    {a a' : Series.Entry} (p : a ∈ k.course) (r : a' ∈ k.course)
    (earlier : before a.history.e.second a'.history.e.second=true)
    (known : a.row.facts.otherKnowledge=true) : a'.row.facts.otherKnowledge=true :=
  Series.known _ _ (consistent h).1 a a' p r earlier known

theorem notTwice (h : Admitted i s q u b k)
    {a a' : Series.Entry} (p : a ∈ k.course) (r : a' ∈ k.course)
    (diff : Series.origin a ≠ Series.origin a') {m n : Model.Recourse}
    (x : m ∈ a.history.actual.payments) (y : n ∈ a'.history.actual.payments) :
    m.payment≠n.payment ∧ (q.unit=.together → m.path=n.path) := by
  obtain ⟨d,data,mem⟩ := old h
  exact Public.sameActual _ _ _ _ data _ mem a a' p r diff m n x y

end Dogma.Repeat.Immediate.SeriesLink
