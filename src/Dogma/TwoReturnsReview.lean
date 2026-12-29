import Dogma.TwoReturnsBalance
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace Dogma.Repeat.ReturnBeforeExpense.TwoReturns
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense title)
open Inbox.Bases




inductive Reference where | open | pointsElsewhere | matched
  deriving DecidableEq, Repr

def link (d : Dossier) (r : Cash) :=
  let a := (main d).input.story
  match DerivedReturn.ground d.terms a.rules a.raw.events r.source with
  | .ok g => if g.closing.id=r.settledBy then Reference.matched else .pointsElsewhere
  | .error _ => .open

theorem link_iff (d r) : link d r=.matched ↔
    let a := (main d).input.story
    ∃ g, DerivedReturn.ground d.terms a.rules a.raw.events r.source=.ok g ∧
      g.closing.id=r.settledBy := by
  simp only [link]
  split
  · next g h => simp [h]
  · next e h => simp [h]

inductive Interpretation where | reserved | settled
  deriving DecidableEq, Repr

def references (m : Interpretation) (d : Dossier) :=
  m == .reserved || d.prior.payouts.all (fun r => link d r == .matched)

def Bound (m : Interpretation) (d : Dossier) : Prop :=
  m=.reserved ∨ ∀ r ∈ d.prior.payouts,
    let a := (main d).input.story
    ∃ g, DerivedReturn.ground d.terms a.rules a.raw.events r.source=.ok g ∧
      g.closing.id=r.settledBy

theorem references_iff (m d) : references m d=true ↔ Bound m d := by
  simp only [references,Bound,Bool.or_eq_true,List.all_eq_true,beq_iff_eq,link_iff]

structure Answer where
  priorPaid : Nat
  priorLeft : Nat
  instructions : List Bundle.Rated
  entries : List Account
  paths : List Conditions

def accountAt (d : Dossier) (z : Integrated.Report) (w : Version) : Answer :=
  ⟨Separate.cash (main d) d.question.discharge .refund,
    Separate.remainder (main d) z d.question.discharge,
    w.letters,(settled d w).items.map (account d),w.plan.course.map (conditionsAt d w)⟩

structure Reply where
  source : Dossier
  previous : ReturnBeforeExpense.Report
  events : List Life.Event
  originals : List Model.Recourse
  links : List (EventId × Reference)
  mode : Interpretation
  candidates : List (Integrated.Report × Version)
  answers : List Answer

def inspect (d : Dossier) (ns : List Note) (m := Interpretation.reserved) : Reply :=
  let vs := if references m d then choices d ns else []
  ⟨d,review d ns,journal d,priorMarks d,d.prior.payouts.map fun r => (r.id,link d r),
    m,vs,vs.map fun p => accountAt d p.1 p.2⟩

theorem original (d ns m) :
    (inspect d ns m).previous=review d ns ∧
    (inspect d ns m).previous.strictResult=Integrated.evaluate (actual d) strict ∧
    (inspect d ns m).events=DerivedReturn.weave
      (d.events++d.book.rows.map ReimbursementCost.Payment.actual) d.prior.payouts ∧
    (inspect d ns m).originals=d.prior.base.story.rules.reimbursements ∧
    (inspect d ns m).previous.events=(inspect d ns m).events := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem proof_iff (d ns m z w) :
    (z,w) ∈ (inspect d ns m).candidates ↔ Bound m d ∧ Accepted d ns z w := by
  rw [←references_iff]
  cases h : references m d <;> simp [inspect,h,choices_iff]

theorem inspect_iff (d ns m a) : a ∈ (inspect d ns m).answers ↔
    Bound m d ∧ ∃ z w, Accepted d ns z w ∧ accountAt d z w=a := by
  change a ∈ ((inspect d ns m).candidates.map fun p => accountAt d p.1 p.2) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨z,w⟩,g,rfl⟩
    obtain ⟨h,s⟩ := (proof_iff ..).mp g
    exact ⟨h,_,_,s,rfl⟩
  · rintro ⟨b,z,w,h,rfl⟩
    exact ⟨(z,w),(proof_iff ..).mpr ⟨b,h⟩,rfl⟩

theorem projection (d ns w) (p : priorMarks d=[]) :
    (∃ z, (z,w) ∈ (inspect d ns .reserved).candidates) ↔ w ∈ (review d ns).accepted := by
  rw [←former d ns w p]
  simp only [proof_iff,←choices_iff,Bound,true_or,true_and]

theorem query (d ns m a j c n r s) :
    (∃ y ∈ (inspect d ns m).answers, y.priorPaid=a ∧ y.priorLeft=j ∧
      ∃ x ∈ y.entries, x.source=s ∧ x.decision=.due d.terms.original c n r) ↔
    Bound m d ∧ ∃ z w, Accepted d ns z w ∧
      Separate.cash (main d) d.question.discharge .refund=a ∧
      Separate.remainder (main d) z d.question.discharge=j ∧
      ∃ x ∈ (settled d w).items, x.event.source=s ∧
        ReturnToDebtor.claim x d.question.plan.trigger d.terms.original c n r := by
  constructor
  · rintro ⟨y,e,h,k,b,g,t,u⟩
    obtain ⟨f,z,w,v,rfl⟩ := (inspect_iff ..).mp e
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp g
    exact ⟨f,z,w,v,h,k,x,p,t,(due v p ..).mp u⟩
  · rintro ⟨f,z,w,v,h,k,x,p,t,u⟩
    exact ⟨_,(inspect_iff ..).mpr ⟨f,z,w,v,rfl⟩,h,k,account d x,
      List.mem_map.mpr ⟨x,p,rfl⟩,t,(due v p ..).mpr u⟩
end Dogma.Repeat.ReturnBeforeExpense.TwoReturns
