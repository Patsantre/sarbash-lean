import Dogma.OffsetLocalRight


set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Offset.Register.Audit.Catalog

def toggle (f : Hearing.File) (x : Bool) :=
  {f with canPrepay:=x,d:={f.d with passive:={f.d.passive with permittedEarly:=x}}}

theorem noEarlyData (v f) (h : addresses v f=false) (x t ok) :
    ¬LocalKey.Admission v (toggle f x) t ok := by
  intro l
  have y := required _ _ _ _ l
  change addresses v f=true at y
  simp [h] at y

theorem onset (v f t) (m : Mature (initial v f t) f.d.passive.term) (x) :
    Hearing.point v (toggle f x) t=Hearing.point v f t :=
  (fixedPoint v (toggle f x) t m).trans (fixedPoint v f t m).symm

theorem notAssumed (s p v es d rows) (ok : review s p v es d=.ok rows)
    (e) (m : e∈through es d) (i who c f) (msg : e.what=.delivery i who)
    (cp : s.copies i=some c) (fd : s.acts c.act=some f)
    (dest : who=c.text.toParty) (req : addresses p.law (stamped f c e)=true)
    (u : (query s.entries (id f.d.passive.b)).bind Entry.setting=none) :
    let g := stamped f c e
    Mature (Hearing.point p.law g e.time) f.d.passive.term ∧
      ∀ x, Hearing.point p.law (toggle g x) e.time=Hearing.point p.law g e.time := by
  have h := List.all_eq_true.mp ((accepted ..).mp ok).2.2.1.2 e m
  rcases (sufficient_iff s p e i who c f msg cp fd).mp h with ne|no|⟨a,b⟩|k
  · exact False.elim (ne dest)
  · simp [req] at no
  · change ((query s.entries (id f.d.passive.b)).bind Entry.setting).map setting=some a at b
    rw [u] at b
    contradiction
  exact ⟨missingMature s p v es d rows ok e m i who c f msg cp fd dest req u,
    onset p.law (stamped f c e) e.time k⟩

theorem actualGround (s p e c f) (h : Dated s p e c f)
    (late : ¬Mature (Hearing.point p.law (stamped f c e) e.time) f.d.passive.term) :
    ∃ q∈s.entries, id q.right.b=id f.d.passive.b ∧ ∃ u,
      q.setting=some u ∧ u.claim=f.d.passive.b ∧
      Early.right s.trade .illustration u=.yes ∧ f.d.passive.permittedEarly=true := by
  obtain ⟨q,m,i,u,x,eq,_,a,k⟩ := h.2.resolve_left late
  exact ⟨q,m,i,u,x,eq,k,a.mpr k⟩
end Dogma.Offset.Register.Audit.Catalog
