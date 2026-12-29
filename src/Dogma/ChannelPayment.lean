import Dogma.ChannelObservations
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 15000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)



def abstractMail (h : Common.History) :=
  {h with e:={h.e with file:=⟨.unknown,.unknown,.unknown,.unknown,.unknown,.unknown,.unknown⟩}}

theorem identify (z s h) (ok : Pair.From z s h) :
    FilingReview.basis z.answer.principal s.source=.eligible h.e.second h.e.claim ∧
    h.e.act=submitted s.noDemand (z.query s.source).regress := by
  have e := ok.1
  simp only [extract,bind,Except.bind,pure,Except.pure] at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  split at e <;> try contradiction
  split at e <;> try contradiction
  rw [←Except.ok.inj e]
  exact ⟨by assumption,rfl⟩

theorem sameCost {z q l l' c h h'}
    (a : Pair.From z (Series.info (form q l) c) h)
    (b : Pair.From z (Series.info (form q l') c) h') :
    abstractMail h=abstractMail h' := by
  have d := (Pair.matchSource _ _ _ a).1
  have d' := (Pair.matchSource _ _ _ b).1
  have same : h.e.obligation=h'.e.obligation := Option.some.inj (d.symm.trans d')
  obtain ⟨v,r⟩ := identify _ _ _ a
  obtain ⟨v',r'⟩ := identify _ _ _ b
  have pair : FilingReview.Basis.eligible h.e.second h.e.claim=.eligible h'.e.second h'.e.claim :=
    v.symm.trans v'
  obtain ⟨u,w⟩ := FilingReview.Basis.eligible.inj pair
  have t : h.e.act=h'.e.act := r.trans r'.symm
  rw [a.2,b.2]
  simp only [abstractMail,collect,u,w,t,same,Series.info]

theorem wholeCourse {z q l l' cs hs hs'}
    (a : Series.Attached z (form q l) cs hs)
    (b : Series.Attached z (form q l') cs hs') :
    hs.map abstractMail=hs'.map abstractMail := by
  induction a generalizing hs' with
  | nil => cases b;rfl
  | cons h _ ih =>
    cases b with
    | cons w rest =>
      simp only [List.map,sameCost h w,ih rest]

theorem ordered {i s q z u ys b k s' z' u' ys' b' k'}
    (a : Case i s q z u ys b k) (w : Case i s' q z' u' ys' b' k') :
    k.course.map (fun e => abstractMail e.history)=k'.course.map (fun e => abstractMail e.history) := by
  have zEq := Except.ok.inj ((real a).1.symm.trans (real w).1)
  subst z'
  obtain ⟨_,_,_,_,hs,r,x,_⟩ := (schedule_iff ..).mp a
  obtain ⟨_,_,_,_,hs',r',x',_⟩ := (schedule_iff ..).mp w
  obtain ⟨_,_,_,_,m⟩ := (Series.inspect_iff ..).mp r
  obtain ⟨_,_,_,_,m'⟩ := (Series.inspect_iff ..).mp r'
  have eq := wholeCourse m m'
  rw [←x,←x',List.map_map,List.map_map] at eq
  exact eq

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
