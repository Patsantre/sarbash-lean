import Dogma.RiskAutonomy


set_option autoImplicit false
namespace Dogma.Indemnify.Increase
open Redress.Fault (Degree Finding visible record locked)
inductive Reading where | claimant | anyParty deriving DecidableEq, Repr
structure Contribution where
  actor : Person
  issue : Key
  degree : Option Degree
  cause : Bool
  amount : Nat
  triggered : Bool
  finding : Finding
  deriving DecidableEq, Repr

def qualifies (v : Reading) (a : Agreement) (i : Incident) (c : Contribution) :=
  c.issue==i.key && (c.actor==a.group.claimant.person ||
    (v==.anyParty && c.actor==a.group.obligor.person)) && c.cause && decide (0<c.amount)
def proof (v a i c stop u) :=
  if qualifies v a i c then
    Redress.Actors.hinge (Redress.Fault.Intent.attitude c.degree)
      (visible c.finding (record stop u))
  else Evidence.no
theorem intentional (v a i c stop u) :
    proof v a i c stop u=.yes ↔
      c.issue=i.key ∧ (c.actor=a.group.claimant.person ∨
      (v=.anyParty ∧ c.actor=a.group.obligor.person)) ∧ c.cause=true ∧ 0<c.amount ∧
      c.degree=some .deliberate ∧ c.finding.atTime.through (record stop u)=true ∧
      c.finding.fact=.yes := by
  have p : Redress.Fault.Intent.attitude c.degree=.yes ↔ c.degree=some .deliberate := by
    cases c.degree with
    | none => decide
    | some k => cases k <;> decide
  have q : visible c.finding (record stop u)=.yes ↔
      c.finding.atTime.through (record stop u)=true ∧ c.finding.fact=.yes := by
    simp [visible]; split <;> simp_all
  unfold proof
  split
  · rename_i h
    simp [qualifies,and_assoc] at h
    simp only [Redress.Actors.verified,p,q]
    exact ⟨fun x => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,x⟩,fun x => x.2.2.2.2⟩
  rename_i h
  simp [qualifies,and_assoc] at h
  simp; intro a b c d; have := h a b c; omega

theorem occurrence (v a i c s t b) :
    proof v a i {c with triggered:=b} s t=proof v a i c s t := rfl

def insurance (available reasonable failed : Bool) (degree : Degree) (caused total : Nat) :=
  if available && reasonable && failed && degree==Degree.deliberate then min total caused else 0
theorem insurer (a r f d n t k) (h : 0<k) : insurance a r f d n t=k ↔
    a=true ∧ r=true ∧ f=true ∧ d=.deliberate ∧ min t n=k := by
  unfold insurance
  split <;> rename_i g <;> simp [Bool.and_eq_true,and_assoc] at g
  · obtain ⟨q,w,e,j⟩ := g; simp [q,w,e,j]
  simp [Ne.symm (Nat.ne_of_gt h)]
  intro i j b c; exact False.elim (g i j b c)

inductive Order where | causal | difference | noFormula deriving DecidableEq, Repr
def lower (v : Order) (gross n inc : Nat) :=
  match v with
  | .causal => min gross (n-inc)
  | .difference => min gross n-inc
  | .noFormula => 0
theorem compare (h n k) :
    lower .difference h n k≤lower .causal h n k ∧
    (lower .difference h n k<lower .causal h n k ↔ h<n ∧ 0<h ∧ 0<k ∧ k<n) := by
  simp [lower]; omega

structure Decision where
  deal : Deal
  event : Key
  duty : Key
  gross : Nat
  award : Nat
  known : Moment
  deriving DecidableEq, Repr
structure File where
  terms : Agreement
  matter : Incident
  issue : Bool
  close : Option Moment
  testimony : Contribution
  act : Option Decision
  deriving DecidableEq, Repr

def may (v : Reading) (f : File) (s : Moment) :=
  proof v f.terms f.matter f.testimony f.close s

def accepted (v : Reading) (f : File) (gross floor : Nat) (j : Decision) :=
  f.issue && j.deal==f.terms.contract && j.event==f.matter.key && j.duty==f.terms.duty &&
    f.matter.date.through j.known && f.close.elim true (fun t => t.through j.known) &&
    j.gross==gross && (j.award==gross ||
    (decide (floor≤j.award ∧ j.award<gross) && may v f j.known==.yes))

theorem reduces (v f gross floor j) (h : j.award<gross) : accepted v f gross floor j=true ↔
    f.issue=true ∧ j.deal=f.terms.contract ∧ j.event=f.matter.key ∧ j.duty=f.terms.duty ∧
    f.matter.date.through j.known=true ∧ f.close.elim true (fun t => t.through j.known)=true ∧
    j.gross=gross ∧ floor≤j.award ∧ may v f j.known=.yes := by
  simp [accepted, Nat.ne_of_lt h, h, and_assoc]
theorem limit (v f gross floor j) (h : accepted v f gross floor j=true) :
    j.award≤gross := by
  simp [accepted,and_assoc] at h; omega

inductive Outcome where | confirmed (n : Nat) | waiting | clash deriving DecidableEq, Repr

def waiting (v : Reading) (f : File) (gross : Nat) (s : Moment) :=
  if !f.issue then Outcome.confirmed gross
  else match may v f s with
    | .no => .confirmed gross
    | .unknown => if locked f.close s then .confirmed gross else .waiting
    | .yes => .waiting
    | .conflict => .clash

def review (v : Reading) (f : File) (gross floor : Nat) (s : Moment) :=
  match f.act.filter (fun j => j.known.through s) with
  | some j => if accepted v f gross floor j then Outcome.confirmed j.award else .clash
  | none => waiting v f gross s

theorem lowered (v f gross floor s n) (h : n<gross) :
    review v f gross floor s=.confirmed n ↔
      ∃ j, f.act=some j ∧ j.known.through s=true ∧
        accepted v f gross floor j=true ∧ j.award=n := by
  have w : waiting v f gross s≠.confirmed n := by
    unfold waiting; cases f.issue <;> cases may v f s <;> cases locked f.close s <;> simp [Ne.symm (Nat.ne_of_lt h)]
  cases b : f.act with
  | none => simp [review,b,Option.filter]; exact w
  | some j =>
    cases t : j.known.through s
    · simp [review,b,t,Option.filter]; exact w
    cases a : accepted v f gross floor j <;> simp [review,b,t,a,Option.filter]
end Dogma.Indemnify.Increase
