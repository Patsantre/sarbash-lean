import Dogma.OffsetDatesReport
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Offset.Register.Audit.Dates

theorem titles (g f) (fit : Sound g f) (p s e c who i a b n)
    (post : Mandate.Founded p s e c who f i a b n) :
    let atTime := Hearing.point p.law (stamped f c e) e.time
    (Mature atTime f.d.active.term ∨ g.special f.d.active.b f.d.active.term=true) ∧
    (Mature atTime f.d.passive.term ∨ ∃ x, g.setting b=some x ∧ x.claim=f.d.passive.b ∧
      Early.right g.trade .illustration x=.yes) := by
  have law := (Mandate.authority _ _ _ _ _ _ _ _ _ _ post).2.2
  obtain ⟨_,_,_,_,_,_,_,r,time,_,_,_,_,access⟩ := law
  change some e.time=some r at time
  cases Option.some.inj time
  rw [adjusted _ _ (show (stamped f c e).canPrepay=(stamped f c e).d.passive.permittedEarly from fit.1)] at access
  obtain ⟨_,_,rfl,rfl,_⟩ := post
  have a := fit.2.1
  refine ⟨?_,?_⟩
  · exact access.1.elim (fun y => Or.inr (a.symm.trans y)) Or.inl
  · exact access.2.1.elim (fun y => Or.inr (ruleKnown _ _ fit y)) Or.inl



theorem loss (p s e c who f i a b n) (post : Mandate.Founded p s e c who f i a b n) :
    let z := apply s (.net i a b n)
    0<n ∧ z.money=s.money ∧ room z f.d.passive+n=room s f.d.passive ∧
      room z f.d.passive<room s f.d.passive := by
  obtain ⟨_,_,_,rfl,_,valid⟩ := post
  have paid := (Portions.posted_iff ..).mpr valid
  obtain ⟨pos,_,le,_⟩ := Portions.debit _ _ _ _ _ paid
  refine ⟨pos,rfl,?_⟩
  simp [apply,room,used] at le ⊢
  omega

theorem risk (g m r p v w es d rows) (ok : review g m r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : Line.action l=.net i a b n) :
    ∃ e ∈ through es d, ∃ f s c who,
      e.uid=l.event ∧ (Ban.registry r v w x).acts i=some f ∧
      Mandate.Founded p s e c who f i a b n ∧
      (let k := Hearing.point p.law (stamped f c e) e.time
       (Mature k f.d.active.term ∨ g.special f.d.active.b f.d.active.term=true) ∧
       (Mature k f.d.passive.term ∨ ∃ setting, g.setting b=some setting ∧
         setting.claim=f.d.passive.b ∧ Early.right g.trade .illustration setting=.yes)) ∧
      (let y := apply s (.net i a b n)
       0<n ∧ y.money=s.money ∧ room y f.d.passive+n=room s f.d.passive ∧
       room y f.d.passive<room s f.d.passive) := by
  obtain ⟨_,_,history,_⟩ := (each _ _ _ _ _ _ _ _ _ ok _ _ _).mp mem
  rw [←(advance_iff ..).mpr history] at inside
  obtain ⟨e,he,s,h,name⟩ := Ban.recordedLine _ _ _ _ _ _ inside
  obtain ⟨k,who,c,f,type,cp,act,_,same,post,_⟩ := Ban.origin _ _ _ _ _ _ _ _ _ _ h net
  have fit := ((accepted ..).mp ok).1.2.1 _ he
  have good := qualified _ _ v w x _ fit k who c f type cp (by rw [same];exact act)
  exact ⟨e,he,f,s,c,who,name.symm,act,post,titles _ _ (good.2 post.1.2.2.2.2.2.1) _ _ _ _ _ _ _ _ _ post,
    loss _ _ _ _ _ _ _ _ _ _ post⟩

theorem shield (g m r p v w es d rows) (ok : review g m r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : Line.action l=.net i a b n) : w.kind b=.other ∧ (v=.either → w.kind a=.other) := by
  obtain ⟨_,rfl⟩ := (accepted ..).mp ok
  obtain ⟨f,_,r1,_,_,_,_,_,_,allow⟩ := Ban.permitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem inside net
  obtain ⟨_,_,f',_,_,_,_,r2,post,_⟩ := risk _ _ _ _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ mem inside net
  simp only [Ban.registry,r1,Option.map,Option.some.injEq] at r2
  subst f'
  have no : Veto.guards v (w.kind a) (w.kind b)≠true := by
    intro bad
    apply allow
    refine Or.inr (Or.inr ?_)
    rw [post.2.2.1,post.2.2.2.1] at bad
    exact bad
  simpa [Veto.guards_iff] using no
end Dogma.Offset.Register.Audit.Dates
