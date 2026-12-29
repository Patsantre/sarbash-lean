import Dogma.LossPetitionTiming
set_option autoImplicit false
namespace Dogma.Personal.End.General.Damages.Amount
open Pleading





inductive Source where
  | contractual
  | noLimit
  | unclear
  deriving DecidableEq

def permitted (x : Case) : Source → Bool
  | .contractual => x.terms.guaranty.totalPaymentLimit==some x.security.surety.cap
  | .noLimit => x.terms.guaranty.totalPaymentLimit.isNone
  | .unclear => false

def bound (x : Case) : Source → Case
  | .noLimit => {x with security:={x.security with
      surety:={x.security.surety with cap:=x.loss.units}}}
  | _ => x

def links (x : Case) (mode : Source) :=
  let z := x.security
  let b := z.surety
  let i := x.terms.guaranty
  inKind z.original.object && z.original.conduct==.doAct &&
    x.closing.record.settled.isEmpty && x.original.debt==z.original &&
    x.facts.breach.debt==z.original && x.facts.breach.kind==.missing &&
    x.original.defaultAt==some x.facts.breach.event && b.due.earlier x.facts.breach.event &&
    x.loss.atTime.earlier (cut x) && x.loss.currency==x.closing.currency &&
    b.warranty==i.id && b.guarantor==i.surety && b.opens==x.terms.signed &&
    permitted x mode && x.terms.spent==0 &&
    x.paid.all (fun p => x.loss.atTime.earlier p.time)


theorem agreement (x) : links x .contractual=matching x := rfl

theorem terms (x mode) (h : links x mode=true) :
    (mode=.contractual ∧ x.terms.guaranty.totalPaymentLimit=some x.security.surety.cap) ∨
    (mode=.noLimit ∧ x.terms.guaranty.totalPaymentLimit=none) := by
  have p : permitted x mode=true := by
    simp only [links,Bool.and_eq_true] at h
    exact h.1.1.2
  cases mode <;> cases e : x.terms.guaranty.totalPaymentLimit <;> simp [permitted,e] at p ⊢ <;> assumption

structure Proof where
  lost : Redress.Loss
  established : Moment

def certified (x : Case) (a : Proof) :=
  a.lost==x.loss && x.loss.atTime.through a.established &&
    a.established.through (cut x)

def Dated (x : Case) (a : Proof) :=
  a.lost=x.loss ∧ x.loss.atTime.through a.established=true ∧
    a.established.through (cut x)=true

theorem dates (x a) : certified x a=true ↔ Dated x a := by
  simp [certified,Dated,and_assoc]

def valid (x : Case) (a : Proof) (v : Rule) (p : Petition) :=
  use x v p && (!(decide (v = .proved)) || a.established.through p.paper.sent)

def Timed (x : Case) (a : Proof) (v : Rule) (p : Petition) :=
  Allowed x p v ∧ (v=.proved → a.established.through p.paper.sent=true)

theorem valid_iff (x a v p) : valid x a v p=true ↔ Timed x a v p := by
  rw [valid,Bool.and_eq_true,use_iff,Timed]
  by_cases u : v=.proved <;> simp [u]

def petitions (x : Case) (a : Proof) (v : Rule) (ps : List Petition) :=
  papers x .liquidation (ps.filter (valid x a v))

theorem petitions_iff (x a v ps d) : d ∈ petitions x a v ps ↔
    ∃ p ∈ ps, Timed x a v p ∧ p.original=x.security.original.key ∧
      p.currency=x.loss.currency ∧ p.paper.debt=x.loss.id ∧
      x.loss.atTime.through p.paper.sent=true ∧ p.paper=d := by
  simp [petitions,papers,List.mem_filter,List.mem_map,relevant,valid_iff,and_assoc]

def readyAt (x : Case) (mode : Source) (a : Proof) :=
  links x mode && certified x a && backed x (cut x) &&
    (Filing.docket (bound x mode).security x.closing {} []).isSome

def money (x : Case) (mode : Source) (a : Proof) (v : Rule) (r : Reading) (ps : List Petition) :=
  if readyAt x mode a then
    evaluate (monetary (bound x mode)) r (petitions x a v ps) (.closure (account x))
  else none

def RightAt (x : Case) (mode : Source) (a : Proof) (v : Rule) (r : Reading)
    (ps : List Petition) (n m : Nat) :=
  links x mode=true ∧ Dated x a ∧ Basis x (cut x) ∧
    (∃ k, Filing.docket (bound x mode).security x.closing {} []=some k) ∧
    Permitted (monetary (bound x mode)) r (petitions x a v ps) n m (.closure (account x))

theorem money_iff (x mode a v r ps n m) : money x mode a v r ps=some (n,m) ↔
    RightAt x mode a v r ps n m := by
  have h : money x mode a v r ps=some (n,m) ↔ readyAt x mode a=true ∧
      evaluate (monetary (bound x mode)) r (petitions x a v ps) (.closure (account x))=some (n,m) := by
    cases z : readyAt x mode a <;> simp [money,z]
  rw [h,evaluate_iff]
  simp only [readyAt,Bool.and_eq_true,dates,backed_iff,Option.isSome_iff_exists,and_assoc,RightAt]

end Dogma.Personal.End.General.Damages.Amount
