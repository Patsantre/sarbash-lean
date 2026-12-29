import Dogma.SingleMoment
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Guarantee.BankLeaves.Single
open Certificate (Paper)
open Obligations.IndependentGuarantee (Terms)

inductive EvidenceMode where | whole | primaryOnly
  deriving Repr,DecidableEq

def permit (v : EvidenceMode) (x : Act) (s : Reading) (t : Moment)
    (c : Act.TimeData) (d : Paper) (g : Terms Key Person) :=
  (v==.primaryOnly || extra x d c) && decide (t.day≤c.untilDay) &&
  same d g && noEarlier x s c g

def Sound (v : EvidenceMode) (x : Act) (s : Reading) (t : Moment)
    (c : Act.TimeData) (d : Paper) (g : Terms Key Person) :=
  x.Origin s t d ∧ d.text.review=.ok (.independent g) ∧
    (v=.primaryOnly ∨ Consistent x d c) ∧ t.day≤c.untilDay ∧ Same d g ∧ Witness x s c g

def inspect (v : EvidenceMode) (x : Act) (s : Reading) (t : Moment)
    (c : Act.TimeData) : Option (Paper × Terms Key Person) := do
  let d ← x.left s t
  match d.text.review with
  | .ok (.independent g) => if permit v x s t c d g then some (d,g) else none
  | _ => none

theorem inspect_iff (v x s t c d g) :
    inspect v x s t c=some (d,g) ↔ Sound v x s t c d g := by
  have gate (q h) : permit v x s t c q h=true ↔
      (v=.primaryOnly ∨ Consistent x q c) ∧ t.day≤c.untilDay ∧ Same q h ∧ Witness x s c h := by
    simp [permit,same_iff,witness_iff,extra_iff,and_assoc]
  erw [inspect,Option.bind_eq_some]
  constructor
  · rintro ⟨q,p,z⟩
    split at z
    · rename_i h k
      split at z
      · rename_i m
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj z)
        exact ⟨(Act.left_iff ..).mp p,k,(gate ..).mp m⟩
      · contradiction
    · contradiction
  · rintro ⟨p,k,r⟩
    exact ⟨d,(Act.left_iff ..).mpr p,by simp [k,(gate ..).mpr r]⟩

theorem issued {v x s t c d g} (h : inspect v x s t c=some (d,g)) :
    (facts x s c).released g (whenAt t) = .ok (some (.recorded (.exact x.step.atTime))) ∧
      (g.validity.start=.dispatch →
        (facts x s c).opening g (whenAt t) =
          .ok (some ⟨.recorded (.exact x.step.atTime),.exact x.step.atTime⟩)) := by
  obtain ⟨p,_,_,a,b,z⟩ := (inspect_iff ..).mp h
  have k := (Act.left_iff ..).mpr p
  exact ⟨moment k b a z,start k b a z⟩

def report (v : EvidenceMode) (x : Act) (s : Reading) (t : Moment) (c : Act.TimeData) :=
  (inspect v x s t c).map fun (d,_) =>
    (d,Intake.Duration.check d.text (facts x s c) t c.certain)

theorem report_iff (v x s t c d n) :
    report v x s t c=some (d,.measured (.nominal n)) ↔
    ∃ g, Sound v x s t c d g ∧
      Intake.Duration.openFact d.text (facts x s c) t c.certain=false ∧
      ∃ w, (facts x s c).windowAt g (whenAt t)=.ok (some w) ∧
      w.first ≤ t.day ∧ t.day ≤ w.last ∧ g.issued≤t.day ∧
      Settlement.Calculates c.facts.observed t.day g.quantity n := by
  erw [report,Option.map_eq_some]
  constructor
  · rintro ⟨⟨b,g⟩,h,j⟩
    obtain ⟨rfl,p⟩ := Prod.mk.inj j
    have q := (inspect_iff ..).mp h
    obtain ⟨_,k,y,w,z⟩ := (Intake.Duration.amount ..).mp p
    obtain rfl := (show g=y by simpa using q.2.1.symm.trans w)
    exact ⟨_,q,k,z⟩
  · rintro ⟨g,m,q,k⟩
    exact ⟨(d,g),(inspect_iff ..).mpr m,Prod.ext rfl
      ((Intake.Duration.amount ..).mpr ⟨m.1.2.2.2.2.2,q,_,m.2.1,k⟩)⟩

theorem earlierHand {x : Act} {s t c d g} (h : inspect .whole x s t c=some (d,g))
    {z} (mark : c.facts.handedToPrincipal=some z) :
    x.created.through (Review.point z)=true ∧ z=x.step.atTime ∧
      x.step.action=.handedOver ∧ d.text.principal=some x.step.recipient := by
  obtain ⟨o,_,v,_⟩ := (inspect_iff ..).mp h
  obtain ⟨a,b,rfl⟩ := (v.resolve_left (by decide)).2.2.1 z mark
  exact ⟨o.2.1.2.2.2.2.2.2.2.1,rfl,a,b⟩

theorem independent (x : Act) (s : Reading) (t : Moment) (c : Act.TimeData) (date : Option Obligations.Surety.Moment) (day : Option Nat)
    (old : Option (Obligations.IndependentGuarantee.Commencement.History Key Person)) :
    report .primaryOnly x s t {c with facts:={c.facts with handedToPrincipal:=date,sentOn:=day,issueHistory:=old}} = report .primaryOnly x s t c := by
  simp only [report,inspect,permit,beq_self_eq_true,Bool.true_or]
  <;> rfl

end Dogma.Guarantee.BankLeaves.Single
