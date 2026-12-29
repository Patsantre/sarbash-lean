import Dogma.OffsetBan
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Dogma.Offset.Register.Audit.Ban

theorem recordedLine (m r p s es l) (h : l ∈ (advance m r p s es).lines) :
    ∃ e ∈ es, ∃ t, row m r p t e=.ok l ∧ l.event=e.uid := by
  induction es generalizing s with
  | nil => simp [advance] at h
  | cons e es ih =>
    cases q : row m r p s e with
    | error => simp [advance,q] at h
    | ok a =>
      simp only [advance,q,List.mem_cons] at h
      rcases h with rfl|mem
      · exact ⟨e,List.mem_cons_self ..,s,q,((row_iff ..).mp q).2.2.1.symm⟩
      obtain ⟨x,hx,t,dec,eq⟩ := ih _ mem
      exact ⟨x,List.mem_cons_of_mem _ hx,t,dec,eq⟩

theorem origin (m r p s e l i a b n) (ok : row m r p s e=.ok l)
    (net : l.action=.net i a b n) :
    ∃ k who c f, e.what=.delivery k who ∧ r.copies k=some c ∧ r.acts i=some f ∧
      f.d.notice.uid=i ∧ c.act=i ∧ Mandate.Founded p s e c who f i a b n ∧
      f.prohibited=false := by
  have q := ((row_iff ..).mp ok).2.1
  rw [net] at q
  have decision := ((okRow ..).mp q).1
  cases type : e.what with
  | payment =>
    simp only [inspect,type,cash_iff] at decision
    obtain ⟨_,_,_,_,_,_,_,_,bad⟩ := decision
    contradiction
  | delivery k who =>
    simp only [inspect,type,delivered_iff] at decision
    obtain ⟨c,f,paper,act,_,_,d⟩ := decision
    have post := (Mandate.net_iff ..).mp d
    have law := (Mandate.authority _ _ _ _ _ _ _ _ _ _ post).2.2
    have hi := post.2.1
    subst i
    exact ⟨k,who,c,f,rfl,paper,act,post.1.1.symm,rfl,post,law.2.1⟩



theorem permitted (m r p v u xs t x) (z : Roll) (ds) (l : Line) (i a b n)
    (ok : (x,some (z,ds)) ∈ versions m r p v u xs t)
    (mem : l ∈ z.lines) (net : l.action=.net i a b n) :
    ∃ f e, r.acts i=some f ∧ f.d.notice.uid=i ∧
      e ∈ through xs t ∧ e.uid=l.event ∧ f.prohibited=false ∧
      x ∈ Veto.worlds (terms u f) ∧ Veto.reject v (terms u f) f.d.notice.what x=false ∧
      ¬Veto.Established v (terms u f) f.d.notice.what := by
  have result := ((versions_iff ..).mp ok).2.2
  have hist := ((Detail.history ..).mp result).2.1
  rw [←(advance_iff ..).mpr hist] at mem
  obtain ⟨e,hx,s,q,id⟩ := recordedLine _ _ _ _ _ _ mem
  obtain ⟨k,who,c,g,_,_,act,number,_,_,clear⟩ := origin _ _ _ _ _ _ _ _ _ _ q net
  cases found : r.acts i with
  | none => simp [registry,found] at act
  | some f =>
    simp only [registry,found,Option.map,Option.some.injEq] at act
    subst g
    simp only [Veto.qualify,Bool.or_eq_false_iff] at clear
    have legal := consistent _ _ _ _ _ _ _ _ _ ok f
    refine ⟨f,e,rfl,number,hx,id.symm,clear.1,legal,clear.2,?_⟩
    intro bad
    have dis := Veto.prohibits _ _ _ _ legal bad
    rw [clear.2] at dis
    contradiction

theorem precluded (m r p v u xs t x) (z : Roll) (ds i f)
    (ok : (x,some (z,ds)) ∈ versions m r p v u xs t)
    (entry : r.acts i=some f) (bad : Veto.Established v (terms u f) f.d.notice.what) :
    ∀ l ∈ z.lines, ∀ a b n, l.action≠.net i a b n := by
  intro l mem a b n net
  obtain ⟨f',_,h,_,_,_,_,_,_,no⟩ := permitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok mem net
  cases Option.some.inj (h.symm.trans entry)
  exact no bad

end Dogma.Offset.Register.Audit.Ban
