import Dogma.OffsetReached
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.Register.Audit.Dates.Roles



def Claimed (g : Grounds) (r : Index) (p : Policy) (v : Veto.Social) (w : Ban.Common)
    (x : Bool × Bool) (s : Ledger) (e : Event) (i a b n : Key) :=
  ∃ k who c f, e.what=.delivery k who ∧ r.copies k=some c ∧ r.acts c.act=some f ∧
    Sound g f ∧ Filed r f.d.active f.bornActive ∧ Filed r f.d.passive f.bornPassive ∧
    Mandate.Founded p s e c who (Veto.qualify v (Ban.terms w f) f x) i a b n

theorem inspect_iff (g r p v w x s e i a b n) (fit : Fit g (papers g r) e) :
    inspect (Ban.registry (register g r) v w x) (runPolicy p) s e=some (.net i a b n) ↔
    Claimed g r p v w x s e i a b n := by
  constructor
  · intro h
    cases type : e.what with
    | payment =>
      simp only [inspect,type,cash_iff] at h
      obtain ⟨_,_,_,_,_,_,_,_,bad⟩ := h
      contradiction
    | delivery k who =>
      simp only [inspect,type,delivered_iff] at h
      obtain ⟨c,u,cp,act,ra,rb,hit⟩ := h
      cases origin : r.acts c.act with
      | none => simp [Ban.registry,register,origin] at act
      | some f =>
        have dest := ((Mandate.net_iff ..).mp hit).1.2.2.2.2.2.1
        have valid := (fit k who c f type cp origin).2 dest
        have q := qualification g f valid v w x
        simp only [Ban.registry,register,origin,Option.map,Option.some.injEq] at act
        subst u
        rw [q.2] at hit
        have fm := (identical g r f valid).mp ⟨ra,rb⟩
        exact ⟨k,who,c,f,type,cp,origin,valid,fm.1,fm.2,
          (posted _ _ _ q.1 ..).mp ((Mandate.net_iff ..).mp hit)⟩
  rintro ⟨k,who,c,f,type,cp,act,valid,ra,rb,take⟩
  simp only [inspect,type,delivered_iff]
  have q := qualification g f valid v w x
  have fm := (identical g r f valid).mpr ⟨ra,rb⟩
  refine ⟨c,encode g (Veto.qualify v (Ban.terms w f) f x),cp,?_,fm.1,fm.2,
    (Mandate.net_iff ..).mpr ((posted _ _ _ q.1 ..).mpr take)⟩
  simp only [Ban.registry,register,act,Option.map,q.2]

theorem rowNet (g m r p v w x s e i a b n) (fit : Fit g (papers g r) e) :
    let reg := Ban.registry (register g r) v w x
    row m reg (runPolicy p) s e=.ok ⟨e.uid,.net i a b n,none⟩ ↔
      attached m reg e=none ∧ Claimed g r p v w x s e i a b n ∧
        safe reg s (.net i a b n)=true := by
  dsimp only
  rw [row_iff,okRow]
  simp only [inspect_iff g r p v w x s e i a b n fit,and_assoc,true_and]
  cases e.what <;> simp [explain]

end Dogma.Offset.Register.Audit.Dates.Roles
