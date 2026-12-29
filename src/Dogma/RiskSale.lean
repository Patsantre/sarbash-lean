import Dogma.RiskEvidence
import Dogma.RiskAutonomy



set_option autoImplicit false
namespace Dogma.Indemnify.Sale
open Dossier (Report)
structure Record where
  seller : Person
  buyer : Person
  company : Person
  former : Moment
  acquired : Moment
  count : Nat
  issued : Nat
  title : Key
  cause : Key
  attributable : Evidence
  deriving Repr, DecidableEq
structure Case where
  base : Bond
  sale : Record
  terms : Agreement
  incident : Incident
  report : Report
  loss : Loss
  deriving Repr, DecidableEq
structure Quote where
  holder : Person
  issuer : Person
  unit : Key
  currency : Key
  count : Nat
  beforePrice : Nat
  afterPrice : Nat
  onDate : Moment
  known : Moment
  connected : Evidence
  deriving Repr, DecidableEq

def history (c : Case) :=
  let r := c.sale
  let a := c.terms
  (a.group.kind==Kind.participation || a.group.kind==Kind.shares) &&
    r.seller==a.group.obligor.person && r.buyer==a.group.claimant.person &&
    r.company != r.buyer && r.company != r.seller && r.company==a.target &&
    r.former.earlier r.acquired && a.agreed.through r.acquired &&
    r.acquired.earlier c.incident.date && r.count==r.issued && decide (0<r.count) &&
    c.base.debtor==r.seller && c.base.creditor==r.buyer && c.base.units==r.count &&
    c.base.object==Object.right r.title && c.base.conduct==Mode.doAct &&
    r.cause==c.incident.key && r.attributable==Evidence.yes &&
    (match c.report.fact with
      | .demand _ _ y | .refusal _ y => y==r.company
      | _ => false)

theorem whole (c) (h : history c=true) :
    c.sale.former.earlier c.sale.acquired=true ∧ c.sale.acquired.earlier c.incident.date=true ∧
    c.sale.count=c.sale.issued ∧ 0<c.sale.count ∧ c.base.units=c.sale.count ∧
    c.base.object=.right c.sale.title ∧ c.sale.cause=c.incident.key ∧
    c.sale.attributable=.yes := by
  simp only [history,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
  obtain ⟨_,_,_,_,_,_,j,_,k,r,p,_,_,i,e,_,m,n,_⟩ := h
  exact ⟨j,k,r,p,i,e,m,n⟩

def matchesQuote (w : Window) (c : Case) (x : Quote) :=
  x.holder==c.sale.buyer && x.issuer==c.sale.company && x.unit==c.loss.unit &&
  x.currency==c.loss.currency && x.count==c.sale.count &&
  c.loss.since.through x.onDate && x.onDate.through w.cut &&
  x.onDate.through x.known && x.known.through w.seen && x.connected==Evidence.yes

def difference (x : Quote) := x.count*(x.beforePrice-x.afterPrice)
def replacement (c : Case) (x : Quote) : Loss :=
  {c.loss with
    subject:=c.terms.subject,bearer:=c.sale.buyer,
    gross:=difference x,restored:=0,since:=x.onDate,due:=x.onDate,known:=x.known}

def select (w : Window) (c : Case) (q : Option Quote) :=
  match c.terms.subject,c.loss.subject,q with
  | .own h,.own k,none =>
    if h=k ∧ c.loss.bearer=c.sale.buyer then some c.loss else none
  | .indirect p h,.indirect t k,none =>
    if p=c.sale.company ∧ p=t ∧ h=k ∧ c.loss.bearer=p then some c.loss else none
  | .depreciation p h,.indirect t k,some x =>
    if p=c.sale.company ∧ p=t ∧ h=k ∧ c.loss.bearer=p ∧ matchesQuote w c x=true then
      some (replacement c x) else none
  | _,_,_ => none

theorem price (w c q p h x)
    (t : c.terms.subject=.depreciation p h) :
    select w c q=some x ↔ ∃ z, q=some z ∧ c.loss.subject=.indirect p h ∧
      p=c.sale.company ∧ c.loss.bearer=p ∧ matchesQuote w c z=true ∧ replacement c z=x := by
  cases r : c.loss.subject <;> cases q <;>
    simp [select,t,r,Defects.if_result,and_assoc]
  constructor
  · rintro ⟨k,rfl,rfl,m,n,l⟩
    exact ⟨rfl,rfl,k,m,n,l⟩
  rintro ⟨rfl,rfl,k,m,n,l⟩
  exact ⟨k,rfl,rfl,m,n,l⟩

theorem retains (w c q p h x) (t : c.terms.subject=.depreciation p h)
    (m : select w c q=some x) :
    ∃ z, q=some z ∧ z.count=c.sale.count ∧ z.holder=c.sale.buyer ∧ z.issuer=p ∧
      x.bearer=c.sale.buyer ∧ c.loss.bearer=c.sale.company ∧ x.unit=c.loss.unit ∧
      x.gross=c.sale.count*(z.beforePrice-z.afterPrice) := by
  obtain ⟨z,k,_,u,r,l,rfl⟩ := (price _ _ _ _ _ _ t).mp m
  simp only [matchesQuote,Bool.and_eq_true,beq_iff_eq,and_assoc] at l
  exact ⟨z,k,l.2.2.2.2.1,l.1,l.2.1.trans u.symm,rfl,r.trans u,rfl,by
    simp [replacement,difference,l.2.2.2.2.1]⟩

def eligibleLoss (w : Window) (c : Case) :=
  history c && supported c.incident w.seen c.loss &&
    matching w.attribution {c.terms with subject:=c.loss.subject} c.incident c.loss &&
    mature w.cut w.extending c.loss && decide (0<c.loss.gross)

def amount (w : Window) (c : Case) (q : Option Quote) := do
  if !eligibleLoss w c then none else
    let x ← select w c q
    Dossier.offer .both .included w c.terms c.base c.incident c.report [x] .afterReturns

theorem onlyOne (w c q n) :
    amount w c q=some n ↔ eligibleLoss w c=true ∧ ∃ x, select w c q=some x ∧
    Dossier.offer .both .included w c.terms c.base c.incident c.report [x] .afterReturns=some n := by
  cases h : eligibleLoss w c <;> simp [amount,h,bind,Option.bind_eq_some]

def award (w : Window) (c : Case) (q : Option Quote) (d : Option Survival.Resolution)
    (exception : Survival.Exception) :=
  (Survival.states c.terms w d).map fun k =>
    (k,if Survival.effect exception k then amount w c q else some 0)

theorem byStatus (w c q d x k n) :
    (k,n) ∈ award w c q d x ↔ k ∈ Survival.states c.terms w d ∧
      n=if Survival.effect x k then amount w c q else some 0 := by
  simp only [award,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,p,rfl,rfl⟩
    exact ⟨p,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨k,p,rfl,rfl⟩
theorem standard (w c q d k n) :
    (k,n) ∈ award w c q d Survival.standard ↔
      k ∈ Survival.states c.terms w d ∧ n=amount w c q := by
  cases k <;> rw [byStatus] <;> rfl

def afterLoss (c : Case) (w : Window) (d : Survival.Resolution) :=
  Survival.report c.terms w d && c.loss.since.earlier d.recognized && c.loss.due.earlier d.recognized

theorem after (w c q d x) (h : afterLoss c w d=true) :
    award w c q (some d) x=[(d.outcome,if Survival.effect x d.outcome then amount w c q else some 0)] := by
  simp only [afterLoss,Bool.and_eq_true] at h
  simp [award,Survival.states,h.1.1]
end Dogma.Indemnify.Sale
