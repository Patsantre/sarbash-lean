import Dogma.FilingByObject
import Dogma.PromiseLossSize
import Dogma.FaultJudgment
set_option autoImplicit false
namespace Dogma.Personal.End.General.Damages
open Dogma.Redress



structure Case where
  security : Impediment.Cover
  closing : Liquidation
  original : Personal.File
  terms : Promise.Cover
  facts : Fault.File
  loss : Loss
  paid : List (Item Delivery)

def cut (x : Case) := x.closing.record.entry.when
def duty (x : Case) := newDuty x.facts.breach x.loss
def claim (x : Case) := Promise.Natural.damage x.original x.loss.currency x.loss.units



def backed (x : Case) (t : Moment) :=
  (Fault.award .business .text x.facts t x.loss).isSome &&
  (Promise.recover x.terms (claim x) t).isSome

def Basis (x : Case) (t : Moment) :=
  Fault.liable (Fault.resolve .business .text x.facts t)=.yes ∧
  Interest x.facts.breach t x.loss ∧ x.loss.id≠x.facts.breach.debt.key ∧
  Promise.Within x.terms (Promise.Natural.damage x.original x.loss.currency 1) t ∧
  0<x.loss.units ∧ Promise.Natural.room x.terms

theorem backed_iff (x t) : backed x t=true ↔ Basis x t := by
  have h : (Fault.award .business .text x.facts t x.loss).isSome=true ↔
      Fault.liable (Fault.resolve .business .text x.facts t)=.yes ∧
      Interest x.facts.breach t x.loss ∧ x.loss.id≠x.facts.breach.debt.key := by
    rw [Option.isSome_iff_exists]
    simp only [Fault.attach]
    simp
  rw [backed,Bool.and_eq_true,h,Option.isSome_iff_exists,claim,Promise.Natural.possible_iff]
  simp only [Basis,and_assoc]

def inKind : Object → Bool
  | .money _ => false
  | _ => true




def matching (x : Case) :=
  let z := x.security
  let b := z.surety
  let i := x.terms.guaranty
  inKind z.original.object && z.original.conduct==.doAct &&
    x.closing.record.settled.isEmpty && x.original.debt==z.original &&
    x.facts.breach.debt==z.original && x.facts.breach.kind==.missing &&
    x.original.defaultAt==some x.facts.breach.event && b.due.earlier x.facts.breach.event &&
    x.loss.atTime.earlier (cut x) && x.loss.currency==x.closing.currency &&
    b.warranty==i.id && b.guarantor==i.surety && b.opens==x.terms.signed &&
    i.totalPaymentLimit==some b.cap && x.terms.spent==0 &&
    x.paid.all (fun p => x.loss.atTime.earlier p.time)

def monetary (x : Case) : Impediment.Cover :=
  ⟨duty x,{x.security.surety with debt:=x.loss.id}⟩
def account (x : Case) : Liquidation :=
  {x.closing with record:={x.closing.record with obligation:=duty x, settled:=x.paid}}



structure Petition where
  original : Key
  currency : Key
  paper : Demand
inductive ProofDate where
  | filing
  | liquidation
  deriving DecidableEq

def relevant (x : Case) (v : ProofDate) (p : Petition) :=
  p.original==x.security.original.key && p.currency==x.loss.currency &&
  p.paper.debt==x.loss.id && x.loss.atTime.through p.paper.sent &&
  (v==.liquidation || backed x p.paper.sent)

def papers (x : Case) (v : ProofDate) (ps : List Petition) :=
  (ps.filter (relevant x v)).map Petition.paper

def ready (x : Case) :=
  matching x && backed x (cut x) &&
    (Filing.docket x.security x.closing {} []).isSome

def resolve (x : Case) (v : ProofDate) (r : Reading) (ps : List Petition) :=
  if ready x then
    evaluate (monetary x) r (papers x v ps) (.closure (account x))
  else none

theorem resolved (x v r ps n m) : resolve x v r ps=some (n,m) ↔
    matching x=true ∧ Basis x (cut x) ∧
    (∃ k, Filing.docket x.security x.closing {} []=some k) ∧
    Permitted (monetary x) r (papers x v ps) n m (.closure (account x)) := by
  have h : resolve x v r ps=some (n,m) ↔ ready x=true ∧
      evaluate (monetary x) r (papers x v ps) (.closure (account x))=some (n,m) := by
    cases q : ready x <;> simp [resolve,q]
  rw [h,evaluate_iff]
  simp only [ready,Bool.and_eq_true,backed_iff,Option.isSome_iff_exists,and_assoc]

end Dogma.Personal.End.General.Damages
