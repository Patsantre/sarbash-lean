import Dogma.OptionalDesk


set_option autoImplicit false
namespace Dogma.Guarantee.Desk.Required.Expression
open Review (point)
inductive When where | dispatch | receiptTime | both deriving DecidableEq, Repr
def scope (x : Case) :=
  let g := doc x
  let m := main x
  x.file.copy.laterDay.isNone && Intake.left x.file.copy.sent (point m.sent) &&
    Issuance.attested (paper x) g.parties.guarantor x.file.copy.signed .yes &&
    !Intake.Duration.backwards (paper x).text && three g.parties &&
    g.issued.through (point m.sent) &&
    decide (0<x.file.face) && Unified.monetary g.object &&
    m.guarantee==g.id && m.toParty==g.parties.guarantor &&
    (Review.arrived (request x)).isSome && (point m.sent).through (receipt x) &&
    (receipt x).through x.cut

def value (x : Case) (t : Moment) (f : Feed) :=
  Reliance.result x.file.copy t f == some (.nominal x.file.face)

def agreed (x : Case) (k : When) (f : Feed) :=
  match k with
  | .dispatch => value x (point (main x).sent) f
  | .receiptTime => value x (receipt x) f
  | .both => value x (point (main x).sent) f && value x (receipt x) f

def entry (x : Case) (k : When) (f : Feed) :=
  scope x && ((doc x).quantity == .fixed x.file.face || agreed x k f)

theorem nominal (x t f) : value x t f=true ↔
    Reliance.readable x.file.copy t=true ∧
    ∃ z, (Reliance.copy x.file.copy).text.review=.ok (.independent z) ∧
      ∃ w, (Intake.chronology x.file.copy.sent f t).windowAt z (.atMoment ⟨t.day,t.pos⟩)=.ok (some w) ∧
        w.first≤t.day ∧ t.day≤w.last ∧ z.issued≤t.day ∧
        Settlement.Calculates f t.day z.quantity x.file.face := by
  simp only [value,beq_iff_eq,Reliance.depends]

theorem fixed (x) : Desk.entry x=true ↔
    scope x=true ∧ (doc x).quantity=.fixed x.file.face := by
  simp only [Desk.entry,scope,Bool.and_eq_true,beq_iff_eq]
  simp only [and_assoc, and_left_comm, and_comm]

theorem route (x k f) : entry x k f=true ↔
    Desk.entry x=true ∨ (scope x=true ∧ agreed x k f=true) := by
  simp only [entry,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,fixed,and_or_left]

theorem unchanged (x k f) (h : (doc x).quantity=.fixed x.file.face) :
    entry x k f=Desk.entry x := by
  apply Bool.eq_iff_iff.mpr
  simp [entry,fixed,h]
end Dogma.Guarantee.Desk.Required.Expression
