import Dogma.OffsetRolePosting
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.Register.Audit.Dates.Roles

def Effect (g : Grounds) (p : Policy) (s : Ledger) (e : Event) (c : Copy)
    (f : Hearing.File) (i a b n : Key) :=
  let t := Hearing.point p.law (stamped f c e) e.time
  let z := apply s (.net i a b n)
  (Mature t f.d.active.term ∨ g.special f.d.active.b f.d.active.term=true) ∧
  (Mature t f.d.passive.term ∨ ∃ x, g.setting b=some x ∧
    x.claim=f.d.passive.b ∧ Early.right g.trade .illustration x=.yes) ∧
  0<n ∧ z.money=s.money ∧ room z f.d.active+n=room s f.d.active ∧
  room z f.d.passive+n=room s f.d.passive ∧ room z f.d.passive<room s f.d.passive

theorem impact (g p s e c who f i a b n) (fit : Sound g f)
    (post : Mandate.Founded p s e c who f i a b n) :
    Effect g p s e c f i a b n := by
  obtain ⟨k,m⟩ := titles _ _ fit _ _ _ _ _ _ _ _ _ post
  obtain ⟨pos,cash,x,y⟩ := loss _ _ _ _ _ _ _ _ _ _ post
  refine ⟨k,m,pos,cash,?_,x,y⟩
  obtain ⟨_,_,rfl,_,_,valid⟩ := post
  have le := (Portions.debit _ _ _ _ _ ((Portions.posted_iff ..).mpr valid)).2.1
  simp [apply,room,used] at le ⊢
  omega

theorem trace (g m r p v w es d rows) (ok : review g m r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : l.action=.net i a b n) :
    let u := Ban.registry (register g r) v w x
    ∃ e s k who c f,
      Reached m u (runPolicy p) {} (through es d) z.lines e l s ∧
      Lawful u s ∧ Lawful u (apply s l.action) ∧
      e.what=.delivery k who ∧ r.copies k=some c ∧ c.act=i ∧ r.acts i=some f ∧
      Filed r f.d.active f.bornActive ∧ Filed r f.d.passive f.bornPassive ∧ Sound g f ∧
      f.prohibited=false ∧ Veto.reject v (Ban.terms w f) f.d.notice.what x=false ∧
      (let h := Veto.qualify v (Ban.terms w f) f x
       Mandate.Founded p s e c who h i a b n ∧ Effect g p s e c h i a b n) := by
  obtain ⟨e,s,onRow⟩ := (onTape _ _ _ _ _ _ _ _ _ ok _ _ _ _ mem).mp inside
  obtain ⟨he,_,_,yes⟩ := belongs _ _ _ _ _ _ _ _ _ onRow
  have fit := ((accepted ..).mp ok).1.2.1 _ he
  have decision := ((okRow ..).mp ((row_iff ..).mp yes).2.1).1
  rw [net] at decision
  obtain ⟨k,who,c,f,type,cp,act,data,ra,rb,posted⟩ :=
    (inspect_iff _ _ _ _ _ _ _ _ _ _ _ _ fit).mp decision
  have key := posted.2.1
  obtain ⟨law,remain⟩ := bounded _ _ _ _ _ _ _ _ onRow
  have h := (Mandate.authority _ _ _ _ _ _ _ _ _ _ posted).2.2.2.1
  simp only [stamped,Veto.qualify,Bool.or_eq_false_iff] at h
  rw [←key] at act
  exact ⟨e,s,k,who,c,f,onRow,law,remain,type,cp,key.symm,act,ra,rb,data,h.1,h.2,
    posted,impact _ _ _ _ _ _ _ _ _ _ _ data posted⟩

theorem shield (g m r p v w es d rows) (ok : review g m r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : Line.action l=.net i a b n) : w.kind b=.other ∧ (v=.either → w.kind a=.other) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,block,posted,_⟩ :=
    trace _ _ _ _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ mem inside net
  have no : Veto.guards v (w.kind a) (w.kind b)≠true := by
    intro bad
    rw [posted.2.2.1,posted.2.2.2.1] at bad
    simp only [Veto.reject,Ban.terms,Bool.or_eq_false_iff] at block
    exact Bool.noConfusion (bad.symm.trans block.2)
  simpa [Veto.guards_iff] using no

end Dogma.Offset.Register.Audit.Dates.Roles
