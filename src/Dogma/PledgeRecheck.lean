import Dogma.PledgeReadings
import Dogma.PledgeLossTrials
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage



def timing (i : Input) (v : Timing) :=
  bar i.file (i.offer.map (duringTerm v i.file i.facts.starts))

theorem timeRule (i) (o) (h : i.offer=some o) :
    timing i .atRefusal=true ↔
      o.request.offered.uid=i.file.payment.paid.delivery.uid ∨
      Refusal.good i.file.payment.primary.b i.file.payment.i.surety o.request=true ∧
      ∃ d ∈ o.denials, liveAt i.file i.facts.starts d.when_=true ∧
        (o.request.offered.what.giver=i.file.payment.primary.b.debtor ∨
          liveAt i.file i.facts.starts o.request.offered.time=true) ∧
        d.proposal=o.request.offered.uid ∧ d.byWhom=i.file.payment.primary.b.creditor ∧
        o.request.offered.time.earlier d.when_=true ∧
        d.when_.through i.file.payment.move.date=true := by
  rw [timing,h];exact stops_iff ..

theorem effect (w l i v) (h : timing i .atRefusal=true) : compare w l i v=[] :=
  precludes w l i v h

theorem legacy (i) : timing i .allRefusals=bar i.file i.offer := by
  unfold timing
  cases i.offer with
  | none => rfl
  | some o =>
    have q : (o.denials.filter fun _ => true)=o.denials := by
      induction o.denials with
      | nil => rfl
      | cons a xs ih => exact congrArg (List.cons a) ih
    simp only [duringTerm,q,Option.map]

namespace Trial
set_option maxRecDepth 30000
set_option maxHeartbeats 5200000

def tiny (n : Nat) := lost 2 1 1 1 n (some 1)
def alternatives (i : Input) :=
  (readings .start Lost.law i).map fun p => (p.1.reduction,p.2.reduction)
def prior (when_ : Moment) (person := 0) :=
  let i := lost 1 1 1 1 0
  let o : Offer :=
    ⟨⟨⟨14,11,⟨1,1⟩,⟨7,person,1,.money 1,1⟩⟩,true,false⟩,[⟨14,1,when_⟩]⟩
  {i with data:={i.data with signed:=⟨1,3⟩}
          offer:=some o
          facts:={i.facts with signed:=⟨1,3⟩,starts:=⟨1,4⟩,changed:=⟨1,5⟩,relianceAsOf:=some ⟨1,3⟩}}
def barriers (i : Input) := (timing i .allRefusals,timing i .atRefusal,timing i .bothActs)

theorem conflict :
    alternatives (tiny 1)=[(0,1)] ∧ alternatives (tiny 0)=[(0,1)] ∧
    alternatives (tiny 90)=[(0,1)] ∧ alternatives (split none)=[(0,2),(1,1)] ∧
    alternatives all=[(1,1)] ∧ alternatives (part (some 5))=[(1,0)] ∧
    Inheritance.Trial.exposure late.file=none := by
  repeat' first | apply And.intro | rfl

theorem happens :
    barriers (prior ⟨1,2⟩)=(true,false,false) ∧
    summary (prior ⟨1,2⟩)=[(1,0,1,0)] ∧
    barriers (prior ⟨1,4⟩)=(true,true,false) ∧
    summary (prior ⟨1,4⟩)=[] ∧
    barriers (prior ⟨1,4⟩ 2)=(true,false,false) ∧
    barriers (prior ⟨2,1⟩)=(true,true,false) ∧
    barriers (prior ⟨2,2⟩)=(false,false,false) ∧
    barriers {all with offer:=some (act 1 ⟨2,0⟩)}=(true,true,true) := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Personal.Transfer.Collateral.Damage
