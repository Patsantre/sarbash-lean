import Dogma.PromiseScope
import Dogma.CoveragePayment


set_option autoImplicit false
namespace Dogma.Personal.Cash.Designation
open Destination Promise

def rule : Rule := {path:=.securityOnly}



def attaches (c : Cover) (x : DebtBalance) (t : Moment) :=
  let a := prepare c x t
  let ready := included c.guaranty c.words c.catalogue c.agreements c.signed x.file &&
    c.signed.through t && x.file.born.through t && decide (c.guaranty.effectiveFrom≤t.day) &&
    x.principal==x.file.debt && c.guaranty.activeOn t.day &&
    c.guaranty.covers x.component && decide (Basis x)
  eligible {a with matured:=ready}

theorem attachment (c x t) : attaches c x t=true ↔
    Founded c.guaranty ∧
    included c.guaranty c.words c.catalogue c.agreements c.signed x.file=true ∧
    c.signed.through t=true ∧ x.file.born.through t=true ∧
    c.guaranty.effectiveFrom≤t.day ∧ x.principal=x.file.debt ∧
    c.guaranty.activeOn t.day=true ∧ c.guaranty.covers x.component=true ∧ Basis x ∧
    x.file.debt.debtor=c.guaranty.debtor ∧ x.file.debt.creditor=c.guaranty.creditor ∧
    (c.guaranty.scope=.specified x.file.debt.key ∨ c.guaranty.scope=.allExistingAndFuture) := by
  simp [attaches,threshold,prepare,and_assoc]

theorem actionNeeds (c x t r) (s : recover c x t=some r) : attaches c x t=true := by
  obtain ⟨⟨i,j,g,⟨_,_,a,b⟩,d⟩,_⟩ := (recover_iff ..).mp s
  apply (attachment ..).mpr
  refine ⟨i,j,g,?_,d⟩
  simp only [Moment.through_iff] at a b ⊢
  omega




def possible (c : Cover) (b : Bond) :=
  c.guaranty.selects b.key b.debtor b.creditor && refers c.words b

theorem necessary (c x t) (h : attaches c x t=true) : possible c x.file.debt=true := by
  obtain ⟨_,g,_,_,_,_,_,_,_,d,e,z⟩ := (attachment ..).mp h
  simp only [included,related,Bool.and_eq_true] at g
  exact (Bool.and_eq_true ..).mpr ⟨(selected ..).mpr ⟨d,e,z⟩,g.1.2.2⟩

def separate (c : Cover) (es : List Entry) :=
  es.all fun u => u.bond.key != c.guaranty.id && (u.secured || !possible c u.bond)

def one (c : Cover) (x : DebtBalance) (p : Payment) (es : List Entry) (a : Entry) :=
  es.filter Entry.secured==[a] && es.any (fun u => !u.secured) &&
  a.bond==x.file.debt && a.born==x.file.born.day && x.principal==a.bond &&
  x.component==.principal && x.due==a.bond.units && separate c es &&
  attaches c x p.whenPaid && decide (0<x.due) &&
  amount (prepare c x p.whenPaid) x.due==x.due

theorem basis (c x p es a) : one c x p es a=true ↔
    es.filter Entry.secured=[a] ∧ (∃ e∈es, e.secured=false) ∧
    a.bond=x.file.debt ∧ a.born=x.file.born.day ∧ x.principal=a.bond ∧
    x.component=.principal ∧ x.due=a.bond.units ∧ separate c es=true ∧
    attaches c x p.whenPaid=true ∧ 0<x.due ∧ amount (prepare c x p.whenPaid) x.due=x.due := by
  simp [one,List.any_eq_true,and_assoc]

theorem other (c x p es a) (h : one c x p es a=true) (u : Entry)
    (e : u∈es) (g : u.secured=false) (y : DebtBalance) (k : y.file.debt=u.bond)
    (t : Moment) :
    attaches c y t=false ∧ recover c y t=none := by
  obtain ⟨_,_,_,_,_,_,_,d,_⟩ := (basis ..).mp h
  have no : possible c u.bond=false := by
    have q := (List.all_eq_true ..).mp d u e
    simp [g] at q
    exact q.2
  have a1 : attaches c y t=false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have m := necessary _ _ _ ok
    simp [k,no] at m
  refine ⟨a1,?_⟩
  cases z : recover c y t with
  | none => rfl
  | some r => have w := actionNeeds _ _ _ _ z; simp [a1] at w

def pick (c x p es a) (s : Signal) :=
  if one c x p es a then some (select rule p es s usual) else none

theorem appoint (c x p es a m ys) :
    pick c x p es a (.only m)=some (.target .appointed ys) ↔
      one c x p es a=true ∧ Histories (.only m) usual ∧ Pool p es ∧
      0<p.units ∧ p.units<principal es ∧ (∃ k, Possible m k) ∧
      (∀ k, Possible m k → Manifest rule.view p es m k) ∧ ys=directGroup es m.forKey := by
  cases h : one c x p es a <;> simp [pick,h,appoint_iff rule p es m usual ys rfl]

theorem silent (c x p es a cause ys) :
    pick c x p es a .absent=some (.target cause ys) ↔
      one c x p es a=true ∧ Pool p es ∧ 0<p.units ∧ p.units<principal es ∧
      (front es).length=1 ∧ cause=.unsecured ∧ ys=front es := by
  cases h : one c x p es a
  · simp [pick,h]
  obtain ⟨l,⟨u,j,n⟩,_⟩ := (basis ..).mp h
  have aIn : a∈es ∧ a.secured=true := List.mem_filter.mp (by rw [l]; simp)
  have has : ∃ e ∈ es, e.secured=true := ⟨a,aIn⟩
  have neg : ¬(∀ e∈es, e.secured=true) := fun q => Bool.noConfusion (n.symm.trans (q u j))
  have dates : Histories .absent usual := (consistent_iff ..).mp rfl
  have no : NoException usual.second := ⟨rfl,rfl⟩
  simp [pick,h,select_iff,Chooses,dates,PrimaryChoice,DefaultChoice,has,neg,no,show rule.isolatedTie=false from rfl,show rule.path=.securityOnly from rfl]

theorem free (c x p es a why ys) (h : pick c x p es a .absent=some (.target why ys)) (u : Entry) :
    u∈ys ↔ u∈es ∧ u.secured=false := by
  obtain ⟨o,_,_,_,_,_,rfl⟩ := (silent ..).mp h
  obtain ⟨_,⟨z,j,n⟩,_⟩ := (basis ..).mp o
  have f : es.any (fun t => !t.secured)=true := List.any_eq_true.mpr ⟨z,j,by simp [n]⟩
  simp [front,f,List.mem_filter]
end Dogma.Personal.Cash.Designation
