import Dogma.GuaranteeCostAudit
import Dogma.GuaranteeCession
import Dogma.Performance
import Dogma.EventKeys


set_option autoImplicit false
namespace Dogma.Guarantee.Match.Two
open End.Accord (Case text money paid)
structure File where
  x : Case
  debt : Bond
  request : Order
  currency : Key
  initial : Nat
  given : List (Item Dogma.Delivery)
  documents : List Review.Appearance
  pact : Cost.Pact

def total (d : File) := volume d.debt d.x.cut d.given
def checked (d : File) :=
  issue .applicant (text d.x) d.debt d.request &&
  d.debt.object==Object.money d.currency && d.debt.units==d.x.limit &&
  decide (total d≤d.debt.units ∧ total d≤d.initial) &&
  Trace.ordered d.given &&
  d.given.all (fun a => d.debt.direct a && a.time.through d.x.cut &&
    (money d.x).all (fun e => a.time.earlier e.time)) &&
  (money d.x).all (Ledger.allowed (text d.x) d.x.cut) &&
  EventKeys.distinct (d.given.map Item.uid ++ (money d.x).map Item.uid ++
    d.x.requests.map (fun r => r.main.demand))

theorem histories (d) :
    checked d=true ↔
    issue .applicant (text d.x) d.debt d.request=true ∧
    d.debt.object=.money d.currency ∧ d.debt.units=d.x.limit ∧
    total d≤d.debt.units ∧ total d≤d.initial ∧ Trace.Admissible d.given ∧
    (∀ a ∈ d.given, Qualifies d.debt a ∧ a.time.through d.x.cut=true ∧
      ∀ e ∈ money d.x, a.time.earlier e.time=true) ∧
    (∀ e ∈ money d.x, Ledger.allowed (text d.x) d.x.cut e=true) ∧
    EventKeys.Unique (d.given.map Item.uid ++ (money d.x).map Item.uid ++
      d.x.requests.map (fun r => r.main.demand)) := by
  simp [checked,Trace.ordered_iff,List.all_eq_true,EventKeys.distinct_iff,direct_iff,and_assoc]

theorem both (d a e) (h : checked d=true) (m : a ∈ d.given) (k : e ∈ money d.x) :
    a.what.giver=(text d.x).parties.principal ∧
    a.what.recipient=d.debt.creditor ∧ e.what.beneficiary=a.what.recipient ∧
    e.what.guarantor=(text d.x).parties.guarantor ∧ e.what.received=true ∧
    a.time.earlier e.time=true := by
  obtain ⟨i,_,_,_,_,_,g,f,_⟩ := (histories ..).mp h
  obtain ⟨_,_,_,_,_,_,_,u,v,_⟩ := (links ..).mp i
  obtain ⟨⟨_,_,w,_⟩,_,y⟩ := g a m
  have z := f e k
  have z := (Bool.and_eq_true ..).mp z |>.1
  simp at z
  unfold Owes at w
  exact ⟨w.1.symm.trans u,w.2.1.symm,z.1.1.1.1.2.trans (v.symm.trans w.2.1),
    z.1.1.1.1.1.2,z.1.1.2,y e k⟩

structure Amounts where
  together : Nat
  claim : Nat
  gap : Nat
  retained : Nat
  deriving Repr, DecidableEq

def risk (d : File) := do
  let n ← Cost.Audit.recover .demand d.x d.documents d.pact d.currency
  if checked d then
    some (Amounts.mk (total d+paid d.x) n (exposure d.initial (total d) n) (paid d.x-n))
  else none

theorem answer (d z) : risk d=some z ↔
    checked d=true ∧ Cost.Audit.Checked .demand d.x d.documents ∧ Cost.ProperFile d.x d.pact d.currency ∧
    ((d.pact.term=.insurance ∧ z.claim=0) ∨ (d.pact.term≠.insurance ∧ z.claim=paid d.x)) ∧
    z.together=total d+paid d.x ∧ z.gap=z.claim-(d.initial-total d) ∧ z.retained=paid d.x-z.claim := by
  have split : risk d=some z ↔ checked d=true ∧
      Cost.Audit.recover .demand d.x d.documents d.pact d.currency=some z.claim ∧
      z.together=total d+paid d.x ∧ z.gap=z.claim-(d.initial-total d) ∧ z.retained=paid d.x-z.claim := by
    cases z with
    | mk t n g r =>
      unfold risk
      cases Cost.Audit.recover .demand d.x d.documents d.pact d.currency with
      | none => simp
      | some k =>
        simp [exposure]
        intro _
        constructor
        · rintro ⟨a,rfl,b,c⟩;exact ⟨rfl,a.symm,b.symm,c.symm⟩
        · rintro ⟨rfl,a,b,c⟩;exact ⟨a.symm,rfl,b.symm,c.symm⟩
  rw [split,Cost.Audit.recover_iff]; simp only [and_assoc]
end Dogma.Guarantee.Match.Two
