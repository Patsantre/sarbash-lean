import Dogma.OffsetRoleTrace
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Offset.Register.Audit.Dates.Roles.Outlook



inductive Source where | quotation | shortList | withoutSocial
  deriving Repr, DecidableEq

def named (s : Source) (k : Veto.Kind) : Veto.Kind :=
  match s with
  | .quotation => k
  | .shortList => if k=.life then .other else k
  | .withoutSocial => .other

def column (s : Source) (w : Ban.Common) :=
  {w with kind:=fun i => named s (w.kind i)}

theorem absent (s k) :
    named s k=.other ↔ k=.other ∨ s=.shortList ∧ k=.life ∨ s=.withoutSocial := by
  cases s <;> cases k <;> simp [named]

theorem barred (s v a b) :
    Veto.guards v (named s a) (named s b)=true ↔
    (s≠.withoutSocial ∧
      (b≠.other ∧ (s=.shortList → b≠.life) ∨
      v=.either ∧ a≠.other ∧ (s=.shortList → a≠.life))) := by
  rw [Veto.guards_iff]
  cases s <;> simp [Ne,absent]

theorem noPermission (v w f x) (h : Veto.reject v (Ban.terms (column .shortList w) f)
    f.d.notice.what x=true) :
    Veto.reject v (Ban.terms (column .quotation w) f) f.d.notice.what x=true := by
  simp only [Veto.reject,Ban.terms,column,Bool.or_eq_true,barred] at h ⊢
  exact h.imp_right (fun k => ⟨by decide,k.2.imp (fun j => ⟨j.1,by simp⟩)
      (fun j => ⟨j.1,j.2.1,by simp⟩)⟩)

def test (s g m r p v w es d) := review g m r p v (column s w) es d

theorem namedOnly (s g m r p v w es d rows) (ok : test s g m r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : Line.action l=.net i a b n) :
    (w.kind b=.other ∨ s=.shortList ∧ w.kind b=.life ∨ s=.withoutSocial) ∧
    (v=.either → w.kind a=.other ∨ s=.shortList ∧ w.kind a=.life ∨ s=.withoutSocial) := by
  obtain ⟨j,k⟩ := Roles.shield g m r p v (column s w) es d rows ok _ _ _ _ _ _ _ _ mem inside net
  exact ⟨(absent ..).mp j,fun h => (absent ..).mp (k h)⟩
end Dogma.Offset.Register.Audit.Dates.Roles.Outlook
