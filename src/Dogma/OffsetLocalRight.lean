import Dogma.OffsetLocalHearing
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Register.Audit.Catalog
theorem walk {m r p y es ls t} (ok : Admits m r p y es ls t) (e) (em : e∈es) :
    ∃ l z, Dates.Roles.Reached m r p y es ls e l z := by
  induction ok with
  | nil => contradiction
  | @next y k ks l ls _z h _ ih =>
    cases em with
    | head => exact ⟨l,y,[],ks,[],ls,rfl,rfl,.nil _,h⟩
    | tail _ q =>
      obtain ⟨v,u,xs,ys,us,vs,te,tl,step,hit⟩ := ih q
      exact ⟨v,u,k::xs,ys,l::us,vs,congrArg (k::·) te,congrArg (l::·) tl,.next h step,hit⟩

def AtRow (s : Source) (p : Policy) (v : Veto.Social) (x : Bool × Bool) (es : List Event)
    (d : Moment) (z : Roll) (e : Event) (l : Line) (y : Ledger) :=
  Dates.Roles.Reached (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p) {}
    (through (es.map action) d) z.lines (action e) l y

theorem covers (s p v es d rows) (ok : review s p v es d=.ok rows)
    (x z ds) (mem : (x,some (z,ds))∈rows) (passed : z.failure=none)
    (e) (em : e∈through es d) :
    ∃ l y, AtRow s p v x es d z e l y := by
  have a := ((each _ _ _ _ _ _ ok _ _ _).mp mem).2.2.1
  simp only [Retains,passed] at a
  unfold AtRow
  rw [cut]
  exact walk a (action e) (List.mem_map_of_mem _ em)

def Entitled (s : Source) (p : Policy) (v : Veto.Social) (x : Bool × Bool)
    (e : Event) (y : Ledger) (i a b n : Key) :=
  ∃ k who c f o,
    e.what=.delivery k who ∧ s.copies k=some c ∧ c.act=i ∧ s.acts i=some f ∧ checked f=true ∧
    c.text=f.d.notice.what ∧ s.sheets k=some o ∧
    Mandate.dated (Mandate.expected f).sent o=Mandate.expected f ∧
    a=serial f.d.active.b ∧ b=serial f.d.passive.b ∧
    Served p y e c who f ∧
    Dates.Roles.Filed (register s) (encode f.d.active) f.bornActive ∧
    Dates.Roles.Filed (register s) (encode f.d.passive) f.bornPassive ∧
    Veto.reject v (Ban.terms (common s.entries s.bar) (caseFile f))
      (statement f f.d.notice.what) x=false ∧
    f.availableRight=.yes ∧ LocalKey.Admission p.law (stamped f c e) e.time true ∧
    Portions.Valid p.volume (room y (encode f.d.active)) (room y (encode f.d.passive)) c.text.amount n

theorem atHearing (s p v es d rows) (ok : review s p v es d=.ok rows)
    (x z e l y i a b n) (pos : AtRow s p v x es d z e l y) :
    l.action=.net i a b n ↔
    Dates.Roles.Claimed (basis s) (register s) p v (common s.entries s.bar) x y (action e) i a b n := by
  obtain ⟨inside,_,_,hit⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ pos
  have fit := ((Dates.Roles.accepted ..).mp ((accepted ..).mp ok).2.2.2).1.2.1 _ inside
  have a := ((okRow ..).mp ((row_iff ..).mp hit).2.1).1
  rw [←Dates.Roles.inspect_iff _ _ _ _ _ _ _ _ _ _ _ _ fit]
  rw [show inspect (Ban.registry (Dates.Roles.register (basis s) (register s)) v
      (common s.entries s.bar) x) (Dates.Roles.runPolicy p) y (action e)=some l.action from a,
    Option.some.injEq]

theorem enough (s p v es d rows) (ok : review s p v es d=.ok rows)
    (x z e l y i a b n) (pos : AtRow s p v x es d z e l y)
    (right : Entitled s p v x e y i a b n) : l.action=.net i a b n := by
  obtain ⟨k,who,c,f,_,ev,cp,rfl,act,g,txt,_,_,rfl,rfl,served,fa,fb,ban,yes,adm,qty⟩ := right
  have copy : (register s).copies k=some (copyOf f c) := by simp [register,cp,act]
  have key : (register s).acts (copyOf f c).act=some (caseFile f) := by simp [register,copyOf,act,g]
  obtain ⟨inside,_⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ pos
  have fit := ((Dates.Roles.accepted ..).mp ((accepted ..).mp ok).2.2.2).1.2.1 _ inside
  have type := (delivery ..).mpr ev
  have can := (permission p.law f c e g txt).mpr ⟨yes,adm⟩
  have release : Veto.qualify v (Ban.terms (common s.entries s.bar) (caseFile f)) (caseFile f) x=
      caseFile f := by
    change Veto.reject _ _ (caseFile f).d.notice.what _=false at ban
    simp only [Veto.qualify,ban,Bool.or_false]
  apply (atHearing _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ pos).mpr
  refine ⟨k,who,copyOf f c,caseFile f,type,copy,key,(fit _ _ _ _ type copy key).2 served.2.2.2.2.2.1,fa,fb,?_⟩
  rw [release]
  refine ⟨?_,rfl,rfl,rfl,?_,qty⟩
  · obtain ⟨u,_,v,w,r,b,z,t⟩ := served
    rw [←(eventTime e).2.2] at v
    rw [←(eventTime e).2.1] at r
    exact ⟨u,by simp [copyOf,caseFile,txt],v,w,r,b,z,t⟩
  rw [(eventTime e).2.1]
  exact can

theorem justified (s p v es d rows) (ok : review s p v es d=.ok rows)
    (x z e l y i a b n) (pos : AtRow s p v x es d z e l y) :
    l.action=.net i a b n ↔ Entitled s p v x e y i a b n := by
  refine ⟨fun h => ?_,enough _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ pos⟩
  obtain ⟨k,who,c',f',ty,cp,key,_,fa,fb,posted⟩ :=
    (atHearing _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ pos).mp h
  obtain ⟨_,_,_,hit⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ pos
  obtain ⟨_,_,w,_,_,doc,_⟩ := (Mandate.matched _ _ _ _ _ ty).mp ((row_iff ..).mp hit).1
  obtain ⟨c,f,o,copy,data,g,_,txt,sh,orig,_⟩ := issued _ _ _ doc
  simp [register,copy,data] at cp
  subst c'
  simp [register,copyOf,data,g] at key
  subst f'
  have no := (Mandate.authority _ _ _ _ _ _ _ _ _ _ posted).2.2.2.1
  simp only [stamped,Veto.qualify,Bool.or_eq_false_iff] at no
  have ban := no.2
  obtain ⟨sv,act,aa,bb,ver,amount⟩ := posted
  change i=c.act at act
  rw [act]
  obtain ⟨u,_,deal,w,sent,dst,fst,law⟩ := sv
  rw [(eventTime e).2.2] at deal
  rw [(eventTime e).2.1] at sent ver
  simp only [Veto.qualify,ban,Bool.or_false] at ver
  have test := (permission p.law f c e g txt).mp ver
  exact ⟨k,who,c,f,o,(delivery ..).mp ty,copy,rfl,data,g,txt,sh,orig,aa,bb,
    ⟨u,txt,deal,w,sent,dst,fst,law⟩,fa,fb,ban,test.1,test.2,amount⟩

theorem completeAnswer (s p v es d rows) (ok : review s p v es d=.ok rows)
    (x z ds) (mem : (x,some (z,ds))∈rows) (passed : z.failure=none)
    (e) (em : e∈through es d) :
    ∃ l∈z.lines, ∃ y, l.event=e.uid ∧ AtRow s p v x es d z e l y ∧
      ∀ i a b n, l.action=.net i a b n ↔ Entitled s p v x e y i a b n := by
  obtain ⟨l,y,r⟩ := covers _ _ _ _ _ _ ok _ _ _ mem passed _ em
  have info := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ r
  exact ⟨l,info.2.1,y,info.2.2.1.symm.trans (eventTime e).1,r,
      fun _ _ _ _ => justified _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ r⟩
end Dogma.Offset.Register.Audit.Catalog
