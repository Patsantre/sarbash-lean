import Dogma.CessionTrials
import Dogma.AssumptionTests



set_option autoImplicit false
namespace Dogma.Cession.Modern

inductive Route where
  | pact (gives takes : Bool)
  | successor (who : Person) (accepted : Bool)
  deriving DecidableEq, Repr

def why (r : Right) (m : Move) : Route → Basis
  | .pact a b => .agreement ⟨m.old,m.next,a,b,r.b.units⟩
  | .successor k a => .inheritance k a

def Consent (m : Move) : Route → Prop
  | .pact a b => a=true ∧ b=true
  | .successor k a => k=m.next ∧ a=true

def effective (r : Right) (m : Move) (z : Route) (t : Moment) :=
  change r ⟨m,why r m z,some m.date⟩ t true

theorem act (r m z t s) : effective r m z t=some s ↔
    m.date.through t=true ∧ Matches r m ∧ 0<r.b.units ∧ r.char=.ordinary ∧
    Consent m z ∧ s=splitAt r m r.b.units := by
  have le : m.date.through m.date=true := by simp [Moment.through_iff]
  cases z <;> simp [effective,change,certain,Option.any,le,count,why,Consent,
    dueTo,signed,pass_iff,and_assoc] <;> intros <;>
      exact ⟨fun k => k.2.symm,fun e => ⟨by assumption,e.symm⟩⟩

theorem agreedOrInherited (r m t) :
    effective r m (.pact true true) t=effective r m (.successor m.next true) t := by
  apply Option.ext
  intro s
  simp [act,Consent]

theorem survives (r m z t s) (p : effective r m z t=some s) :
    Content r.b s.acquired.b ∧ s.acquired.b.debtor=r.b.debtor ∧
    s.acquired.b.creditor=m.next ∧ s.acquired.b.creditor≠r.b.creditor ∧
    s.acquired.terms=r.terms ∧ s.prior.b.units=0 := by
  obtain ⟨_,⟨_,_,_,a,b,_⟩,_,_,_,rfl⟩ := (act ..).mp p
  simp [splitAt,Content,a,Ne.symm b]

def Rigid (r : Right) := ∀ m z t s, effective r m z t=some s →
  s.acquired.b.creditor=r.b.creditor ∧ s.acquired.b.debtor=r.b.debtor

theorem boundary (r) : Rigid r ↔
    ¬∃ m : Move, Matches r m ∧ 0<r.b.units ∧ r.char=.ordinary := by
  constructor
  · rintro h ⟨m,a,b,c⟩
    have q : effective r m (.pact true true) m.date=some (splitAt r m r.b.units) :=
      (act ..).mpr ⟨by simp [Moment.through_iff],a,b,c,⟨rfl,rfl⟩,rfl⟩
    exact (survives _ _ _ _ _ q).2.2.2.1 (h _ _ _ _ q).1
  · intro h m z t s p
    obtain ⟨_,a,b,c,_⟩ := (act ..).mp p
    exact (h ⟨m,a,b,c⟩).elim

namespace Examples
open Trials
def run (z : Route) (d := cut) (n := 100) (k := Kind.ordinary) :=
  (effective (claim n k) m z d).map fun s => (s.acquired.b.creditor,s.acquired.b.units)
theorem history :
    run (.pact true true)=some (6,100) ∧ run (.pact false true)=none ∧
    run (.successor 6 true)=some (6,100) ∧ run (.successor 6 false)=none ∧
    run (.successor 7 true)=none ∧ run (.pact true true) ⟨5,0⟩=none ∧
    run (.successor 6 true) ⟨5,0⟩=none ∧ run (.pact true true) cut 0=none ∧
    run (.successor 6 true) cut 0=none ∧ run (.pact true true) cut 100 .bodily=none ∧
    run (.successor 6 true) cut 100 .maintenance=none ∧
    run (.pact true true) m.date=some (6,100) := by
  repeat' first | apply And.intro | rfl

theorem counter : ¬Rigid (claim 100) := by
  rw [boundary]
  exact fun h => h ⟨m,by unfold Matches; decide,by decide, rfl⟩
end Examples

namespace Debt
open Assumption Assumption.Trials

def changed (l : Letter) (c : EvidenceOfConsent) : Option (Moment × Bond) :=
  match atSix l c with
  | .changed t => some (t,replace original .debtor two.ref.incoming)
  | _ => none

theorem given (l : Letter) (h : (Moment.mk 10 0).earlier l.established=false) (d b) :
    changed l (.inAdvance true false ⟨1,0⟩) = some (d,b) ↔
    arrival two ⟨3,0⟩ ⟨6,0⟩ ⟨10,0⟩ l=some d ∧ Content original b ∧
    b.debtor=7 ∧ b.creditor=1 := by
  have k : changed l (.inAdvance true false ⟨1,0⟩) = some (d,b) ↔
      atSix l (.inAdvance true false ⟨1,0⟩)=.changed d ∧ replace original .debtor two.ref.incoming=b := by
    unfold changed
    cases atSix l (.inAdvance true false ⟨1,0⟩) <;> simp
  rw [k,replace_iff]
  unfold atSix
  rw [prior_iff _ _ _ _ _ _ _ _ (by decide) h (by rfl)]
  simp [original,two,pact, Moment.through, Moment.earlier,and_assoc,and_left_comm,and_comm]

theorem letters :
    changed (letter 9) (.inAdvance true false ⟨1,0⟩)=none ∧
    changed (letter 5) (.inAdvance true false ⟨1,0⟩)=some (⟨5,0⟩,{original with debtor:=7}) ∧
    changed (letter 5) .missing=none ∧ changed (letter 5) .unknown=none := by
  repeat' first | apply And.intro | rfl
end Debt
end Dogma.Cession.Modern
