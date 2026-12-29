import Dogma.OffsetRoleTrace
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Offset.Register.Audit
theorem subjectAt (f : Hearing.File) (o : Original)
    (h : Mandate.dated (Mandate.expected f).sent o=Mandate.expected f) :
    o.subject=matter f := by
  have fixed (t : Moment) (q : Original) : (Mandate.dated t q).subject=q.subject := by
    cases e : q.route <;> simp [Mandate.dated,e]
  have key := congrArg Original.subject h
  rw [fixed] at key
  rw [key]
  unfold Mandate.expected
  split
  · rfl
  rw [fixed];rfl

namespace Dates.Roles


theorem groundedTitle (g docs r p v w es d rows)
    (ok : review g (.grounded docs) r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : l.action=.net i a b n) :
    ∃ e∈through es d, ∃ k who c f o,
      e.what=.delivery k who ∧ e.uid=l.event ∧ r.copies k=some c ∧ c.act=i ∧ r.acts i=some f ∧
      docs k=some o ∧ o.subject=matter f ∧ a=f.d.active.b.key ∧ b=f.d.passive.b.key ∧
      (Mature (Hearing.point p.law (stamped f c e) e.time) f.d.active.term ∨
       g.statute a=some (f.d.active.b,f.d.active.term)) := by
  obtain ⟨e,s,k,who,c,f,reached,_,_,type,cp,key,act,_,_,_,_,_,post,effect⟩ :=
    trace _ _ _ _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ mem inside net
  obtain ⟨he,_,id,yes⟩ := belongs _ _ _ _ _ _ _ _ _ reached
  have att := ((row_iff ..).mp yes).1
  obtain ⟨u,h,o,copy,src,doc,read⟩ := (Mandate.matched _ _ _ _ _ type).mp att
  change r.copies k=some u at copy
  cases Option.some.inj (cp.symm.trans copy)
  rw [key] at src
  simp only [Ban.registry,register,act,Option.map,Option.some.injEq] at src
  subst h
  have sub : o.subject=matter f := subjectAt _ _ read
  have left : a=f.d.active.b.key := post.2.2.1
  have right : b=f.d.passive.b.key := post.2.2.2.1
  refine ⟨e,he,k,who,c,f,o,type,id,cp,key,act,doc,sub,left,right,?_⟩
  rcases effect.1 with q|q
  · exact Or.inl q
  · rw [left];exact Or.inr ((Grounds.forRight ..).mp q)
end Dates.Roles
end Dogma.Offset.Register.Audit
