import Dogma.RiskGroupReading




set_option autoImplicit false
namespace Dogma.Indemnify.Dossier.Group.SaleFile.Litigation
open Sale (Case)
open Sale.Document (Instrument account)
open Reading (status amountAt)

def history (c : Case) :=
  let r := c.sale
  let a := c.terms
  (a.group.kind==Kind.participation || a.group.kind==Kind.shares) &&
    r.seller==a.group.obligor.person && r.buyer==a.group.claimant.person &&
    r.company != r.buyer && r.company != r.seller && r.company==a.target &&
    a.agreed.through r.acquired &&
    r.acquired.earlier c.incident.date && r.count==r.issued && decide (0<r.count) &&
    c.base.debtor==r.seller && c.base.creditor==r.buyer && c.base.units==r.count &&
    c.base.object==Object.right r.title && c.base.conduct==Mode.doAct &&
    r.cause==c.incident.key && r.attributable==Evidence.yes &&
    (match c.report.fact with
      | .demand _ _ y | .refusal _ y => y==r.company
      | _ => false)

def matchesSale (i : Instrument) (c : Case) :=
  i.proven==Evidence.yes && c.base.basis==Ground.agreement &&
    c.base.source==i.source && c.base.deal==i.contract && c.base.key==c.terms.main &&
    c.terms.contract==i.contract && c.terms.duty != c.terms.main &&
    c.sale==i.deed && c.terms==i.clause && history c

def eligibleLoss (w : Window) (c : Case) :=
  history c && supported c.incident w.seen c.loss &&
    matching w.attribution {c.terms with subject:=c.loss.subject} c.incident c.loss &&
    mature w.cut w.extending c.loss && decide (0<c.loss.gross)

def admissible (f : File) :=
  let c := f.facts
  f.agreement.confirmed==Evidence.yes && f.agreement.coverage==f.terms &&
    f.terms.text==c.terms && scopeAgrees f.terms c &&
    matchesSale f.agreement.original c &&
    statedGroup f.terms c.base c.incident f.date c.report &&
    eligibleLoss f.date c && Sale.select f.date c none==some c.loss &&
    Recovery.supportedBy f.date c.terms c.loss f.payments f.recovery &&
    matching f.date.attribution c.terms c.incident c.loss && f.fromBreach != Evidence.conflict

def old (c : Case) := c.sale.former.earlier c.sale.acquired

theorem legacy (c : Case) :
    Sale.history c=true ↔ old c=true ∧ history c=true := by
  cases h : c.sale.former.earlier c.sale.acquired <;>
    simp [Sale.history,old,history,h]
  intros
  rfl

theorem boundary (f : File) :
    SaleFile.admissible f=true ↔ old f.facts=true ∧ admissible f=true := by
  cases h : old f.facts <;>
    simp only [SaleFile.admissible,admissible,Sale.Document.matchesSale,matchesSale,
      Sale.eligibleLoss,eligibleLoss,Bool.and_eq_true,legacy,h,Bool.false_eq_true,
      false_and,true_and,and_false]

def read (f : File) (d : Option Survival.Resolution) (x : Survival.Exception) :=
  if admissible f then
    some (paid f,status f,(allowed f d x).map fun r =>
      (r.1,r.2.1,(amountAt f r.1 x r.2.1).map (account (paid f))))
  else none

theorem unchanged (f d x) (h : old f.facts=true) :
    read f d x=Reading.read f d x := by
  simp only [read,Reading.read,boundary,h,true_and]

theorem oneRecord (f d x n s rs) (h : read f d x=some (n,s,rs)) :
    paid f=n ∧ status f=s ∧
    ∀ g k z, (g,k,z) ∈ rs ↔ Causes.Allocation (rows f) g ∧
      k ∈ Survival.states f.facts.terms f.date d ∧
      z=(amountAt f g x k).map (account n) := by
  cases a : admissible f <;> simp [read,a] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨rfl,rfl,?_⟩
  intro g k z
  simp only [allowed,List.mem_map,Joint.collect,Causes.every,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨y,u,t,v,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨u,v,rfl⟩
  rintro ⟨u,v,rfl⟩
  exact ⟨_,⟨g,u,k,v,rfl⟩,rfl,rfl,rfl⟩


theorem creditor (t : Term) (w : Window) (r : Report) (actor kind y x)
    (p : r.fact=.demand actor kind y) (s : t.scope=.creditor) :
    selected t w r x=.yes ↔ external t.text actor y=true ∧
      ∃ c, x=some c ∧ confirmed w r actor y c=true ∧ c.born.through r.date=true ∧
        c.standing=.yes := by
  cases e : external t.text actor y <;> cases x <;>
    simp [selected,p,e,holder,s,based,Option.all,and_assoc]
  (repeat' split) <;> simp_all [and_assoc]
  all_goals intro a b; contradiction

end Dogma.Indemnify.Dossier.Group.SaleFile.Litigation
