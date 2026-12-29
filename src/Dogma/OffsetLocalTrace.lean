import Dogma.OffsetLocalJournal
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Register.Audit.Catalog
def Dated (s : Source) (p : Policy) (e : Event) (c : Copy) (f : Hearing.File) :=
  let t := Hearing.point p.law (stamped f c e) e.time
  let a := f.d.active
  let b := f.d.passive
  (Mature t a.term ∨ ∃ q∈s.entries, id q.right.b=id a.b ∧ q.statute=some (a.b,a.term)) ∧
  (Mature t b.term ∨ ∃ q∈s.entries, id q.right.b=id b.b ∧ ∃ u, q.setting=some u ∧ u.claim=b.b ∧
    Early.right s.trade .illustration u≠.clash ∧
    (b.permittedEarly=true ↔ Early.right s.trade .illustration u=.yes) ∧
    Early.right s.trade .illustration u=.yes)

theorem dates (s p e c f y i a b n)
    (ok : Dates.Sound (basis s) (caseFile f))
    (post : Dates.Roles.Effect (basis s) p y (action e) (copyOf f c) (caseFile f) i a b n)
    (hb : b=serial f.d.passive.b) :
    Dated s p e c f := by
  obtain ⟨la,lb,_⟩ := post
  rw [time] at la lb
  constructor
  · rcases la with h|h
    · exact Or.inl h
    exact Or.inr (statutory _ _ _ _ ((Dates.Grounds.forRight ..).mp h))
  rcases lb with h|⟨w,l,_,t⟩
  · exact Or.inl h
  rw [hb] at l
  have u : (basis s).setting (caseFile f).d.passive.b.key≠none := by
    change (basis s).setting (serial f.d.passive.b)≠none
    rw [l]
    simp
  obtain ⟨q,m,j,v,x,y,k,r⟩ := authority _ _ _ f.d.passive.b ok rfl u
  refine Or.inr ⟨q,m,j,v,x,y,k,r,?_⟩
  rcases ok.2.2 with ⟨_,no,_⟩|⟨w',l',_,_,t'⟩
  · exact False.elim (u no)
  cases Option.some.inj (l'.symm.trans l)
  exact r.mp (t'.mpr t)

def Done (s : Source) (p : Policy) (v : Veto.Social) (x : Bool × Bool)
    (es : List Event) (d : Moment) (z : Roll) (l : Line) (i a b n : Key) :=
  ∃ e∈through es d, ∃ k who c f o y,
   e.what=.delivery k who ∧ e.uid=l.event ∧ s.copies k=some c ∧ c.act=i ∧ s.acts i=some f ∧
   checked f=true ∧ c.text=f.d.notice.what ∧ s.sheets k=some o ∧
   Mandate.dated (Mandate.expected f).sent o=Mandate.expected f ∧ o.subject=matter f ∧
   a=serial f.d.active.b ∧ b=serial f.d.passive.b ∧
   Dates.Roles.Reached (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p) {}
     (through (es.map action) d) z.lines (action e) l y ∧
   Served p y e c who f ∧ Dated s p e c f ∧
   Dates.Roles.Filed (register s) (encode f.d.active) f.bornActive ∧
   Dates.Roles.Filed (register s) (encode f.d.passive) f.bornPassive ∧
   f.prohibited=false ∧ Veto.reject v (Ban.terms (common s.entries s.bar) (caseFile f))
     (statement f f.d.notice.what) x=false ∧
   Hearing.verdict p.law (stamped (caseFile f) (copyOf f c) (action e)) e.time=.yes ∧
   Portions.Valid p.volume (room y (encode f.d.active)) (room y (encode f.d.passive)) c.text.amount n ∧
   0<n ∧ (apply y l.action).money=y.money ∧
   room (apply y l.action) (encode f.d.active)+n=room y (encode f.d.active) ∧
   room (apply y l.action) (encode f.d.passive)+n=room y (encode f.d.passive)



theorem trace (s p v es d rows) (ok : review s p v es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds))∈rows)
    (inside : l∈z.lines) (net : l.action=.net i a b n) :
    Done s p v x es d z l i a b n := by
  obtain ⟨u,y,k,who,c',f',r,_,_,ty,cp,act,entry,fa,fb,sound,openF,bar,post,effect⟩ :=
    Dates.Roles.trace _ _ _ _ _ _ _ _ _ ((accepted ..).mp ok).2.2.2 _ _ _ _ _ _ _ _ mem inside net
  obtain ⟨um,_,uid,yes⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ r
  rw [cut] at um
  obtain ⟨e,em,rfl⟩ := List.mem_map.mp um
  obtain ⟨_,_,w,_,_,doc,_⟩ := (Mandate.matched _ _ _ _ _ ty).mp ((row_iff ..).mp yes).1
  obtain ⟨c,f,o,copy,data,g,_,txt,sh,orig,sub,_⟩ := issued _ _ _ doc
  simp [register,copy,data] at cp
  subst c'
  change c.act=i at act
  rw [act] at data
  simp [register,data,g] at entry
  subst f'
  have eq := eventTime e
  rw [eq.1] at uid
  obtain ⟨sv,_,aa,bb,ver,amount⟩ := post
  refine ⟨e,em,k,who,c,f,o,y,(delivery ..).mp ty,uid,copy,act,data,g,txt,sh,orig,sub,aa,bb,
    r,?_,dates _ _ _ _ _ _ _ _ _ _ sound effect bb,fa,fb,openF,bar,?_,amount,?_⟩
  · obtain ⟨key,_,deal,no,sent,dest,first,law⟩ := sv
    rw [eq.2.2] at deal
    rw [eq.2.1] at sent
    exact ⟨key,txt,deal,no,sent,dest,first,law⟩
  · unfold Veto.qualify at ver
    simp only [bar,Bool.or_false] at ver
    rw [eq.2.1] at ver
    exact ver
  · rw [net]
    exact ⟨effect.2.2.1,effect.2.2.2.1,effect.2.2.2.2.1,effect.2.2.2.2.2.1⟩
end Dogma.Offset.Register.Audit.Catalog
