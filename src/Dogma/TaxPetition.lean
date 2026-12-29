import Dogma.RiskTaxAuthority




set_option autoImplicit false
namespace Dogma.Indemnify.Increase.Tax.Petition
open Ledger (Submission supportedAt)

structure Demand where
  person : Person
  opponent : Person
  agreement : Deal
  number : Key
  investigation : Key
  item : Key
  unit : Key
  requested : Nat
  filed : Moment
  deriving Repr, DecidableEq

inductive Reading where
  | entire
  | part
  deriving Repr, DecidableEq

def same (f : File) (l : Loss) (q : Demand) :=
  q.person==f.terms.group.obligor.person && q.opponent==f.terms.group.claimant.person &&
  q.person != q.opponent && q.agreement==f.terms.contract && q.number==f.terms.duty &&
  q.investigation==f.matter.key && q.item==l.id && q.unit==l.unit

def submittedInTime (f : File) (w : Window) (t : Moment) :=
  w.cut.through t && t.through w.seen && f.close.all (fun d => t.through d)




structure Quantified where
  testimony : Submission
  figure : Option (Nat × Moment)
  deriving Repr, DecidableEq

def established (x : Quantified) (t : Moment) :=
  x.figure.any fun a => a.1==x.testimony.proof.amount &&
    x.testimony.proof.denied.through a.2 && a.2.through t

def opens (f : File) (w : Window) (l : Loss) (x : Quantified) (t : Moment) :=
  let u := {w with seen:=t}
  submittedInTime f w t && supportedAt f u l x.testimony &&
    occurs .both .included f.terms f.matter w.cut &&
    Record.initial f u [l] none==some l.gross && established x t

def right (f : File) (w : Window) (l : Loss) (x : Quantified) (t : Moment) :=
  if opens f w l x t then
    match may .claimant f t with
    | .yes => some x.testimony.proof.amount
    | .no => some 0
    | _ => none
  else none

def within (what : Reading) (n q : Nat) :=
  decide (0<q) && match what with
    | .entire => q==n
    | .part => decide (q≤n)

def canAsk (what : Reading) (f : File) (w : Window) (l : Loss)
    (x : Quantified) (q : Demand) :=
  same f l q && (right f w l x q.filed).any fun n => within what n q.requested

theorem independent (f w l x t issue act) :
    right {f with issue:=issue,act:=act} w l x t=right f w l x t := by rfl

theorem evidence (f w l x t) (h : opens f w l x t=true) :
    relates f.terms f.matter x.testimony.proof=true ∧
    f.testimony=contribution x.testimony.proof ∧ x.testimony.proof.amount≤l.gross ∧
    x.testimony.link=link f.terms ∧ x.testimony.item=l ∧
    ∃ d, x.figure=some (x.testimony.proof.amount,d) ∧
      x.testimony.proof.denied.through d=true ∧ d.through t=true := by
  simp only [opens,supportedAt,established,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,Option.any,and_assoc] at h
  obtain ⟨_,a,b,c,r,_,_,_,_,_,_,_,n,_,_,_,p⟩ := h
  refine ⟨r,c,n,a,b,?_⟩
  cases q : x.figure with
  | none => simp [q] at p
  | some k =>
    obtain ⟨m,d⟩ := k
    simp [q] at p
    exact ⟨d,by simp [p]⟩

theorem proved (f : File) (w l x t n) (p : 0<n) :
    right f w l x t=some n ↔ opens f w l x t=true ∧
      x.testimony.proof.amount=n ∧ may .claimant f t=.yes := by
  cases a : opens f w l x t <;> cases b : may .claimant f t <;>
    simp [right,a,b,Ne.symm (Nat.ne_of_gt p)]

theorem measure (f : File) (w l x t n) (p : 0<n) (h : right f w l x t=some n) :
    let y := x.testimony.proof
    n≤l.gross ∧ (∃ d, y.document=some d ∧ d.earlier y.denied=true) ∧
      (¬∃ r, y.submitted=some r ∧ r.through y.denied=true) ∧
      y.link=true ∧ 0<y.amount ∧ y.degree=some .deliberate ∧
      y.finding.atTime.through (Redress.Fault.record f.close t)=true ∧ y.finding.fact=.yes := by
  obtain ⟨a,rfl,m⟩ := (proved _ _ _ _ _ _ p).mp h
  obtain ⟨r,c,b,_⟩ := evidence _ _ _ _ _ a
  unfold may at m
  rw [c] at m
  exact ⟨b,(available_iff _ _ _ _ _ r).mp m⟩

theorem asks (what : Reading) (f w l x q) :
    canAsk what f w l x q=true ↔ same f l q=true ∧
      0<q.requested ∧ opens f w l x q.filed=true ∧ may .claimant f q.filed=.yes ∧
      (match what with
      | .entire => q.requested=x.testimony.proof.amount
      | .part => q.requested≤x.testimony.proof.amount) := by
  cases what <;> cases a : opens f w l x q.filed <;> cases b : may .claimant f q.filed <;>
    simp [canAsk,right,a,b,within,Option.any,and_assoc]
  all_goals intro _ h;omega

end Dogma.Indemnify.Increase.Tax.Petition
