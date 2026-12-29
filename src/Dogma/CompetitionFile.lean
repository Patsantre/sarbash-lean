import Dogma.SecurityFile


set_option autoImplicit false
namespace Dogma.Competition.Attach
open Replacement Cession.Bundle

structure Inventory where
  debt : Bond
  due : Moment
  complete : Bool
  entries : List Satellite
  deriving Repr, DecidableEq

def checkedRefs (a : Attributes) (xs : List Satellite) :=
  pointer earns xs a.interestTerms==a.interestTerms &&
    pointer secures xs a.security==a.security

theorem identifies (a xs k) (ok : checkedRefs a xs=true) :
    (a.interestTerms=some k → ∃ s∈xs,s.term.key=k ∧ earns s.kind=true) ∧
    (a.security=some k → ∃ s∈xs,s.term.key=k ∧ secures s.kind=true) := by
  simp only [checkedRefs,Bool.and_eq_true,beq_iff_eq] at ok
  constructor
  · intro p; exact ((pointer_iff ..).mp (ok.1.trans p)).2
  · intro p; exact ((pointer_iff ..).mp (ok.2.trans p)).2

def acquired (f : Facts) (i : Inventory) :=
  attached .together (Cession.Third.move f f.act.uid) i.entries
def live (f : Facts) (i : Inventory) :=
  i.entries.filter (present (Cession.Third.move f f.act.uid))



def covers (l : Limits) (x : Attributes) (ys : List Satellite) :=
  (x.security.isSome || (!l.lawKeepsSecurity && !l.agreementKeepsSecurity)) &&
    ys.all (fun s =>
      (!earns s.kind || x.interestTerms==some s.term.key) &&
      (!secures s.kind || (x.security==some s.term.key && Book.grounds l s.term)))

def ready (f : Facts) (l : Limits) (x : Attributes) (i : Inventory) :=
  i.complete && i.debt==f.bond && i.due==x.due &&
    Many.distinct (f.bond.key :: i.entries.map (·.term.key)) &&
    checkedRefs x (i.entries.filter (present (Cession.Third.move f f.act.uid))) &&
    pointer secures (acquired f i) x.security==related l x &&
    covers l x (live f i)

def audit (v : Replacement.Reading) (f l x i) :=
  if ready f l x i then (cleared v f l x).filter (fun a => checkedRefs a.terms (acquired f i))
  else none

theorem readback (v f l x i p) : audit v f l x i=some p ↔
    ready f l x i=true ∧ cleared v f l x=some p ∧ checkedRefs p.terms (acquired f i)=true := by
  unfold audit
  cases ready f l x i <;> cases cleared v f l x <;> simp [Option.filter]
  exact ⟨fun ⟨h,e⟩ => ⟨e,e ▸ h⟩,fun ⟨e,h⟩ => ⟨e.symm ▸ h,e⟩⟩

theorem attachedTo (v f l x i p) (ok : audit v f l x i=some p) :
    i.debt=f.bond ∧ i.due=p.terms.due ∧ p.terms.due=f.t.due ∧
    p.acquired.key=f.bond.key ∧ p.acquired.source=f.bond.source ∧
    p.acquired.debtor=f.bond.debtor ∧ p.acquired.creditor=f.person ∧
    p.terms.interestTerms=x.interestTerms ∧ p.terms.security=related l x ∧
    ∀ k, (p.terms.interestTerms=some k → ∃ s∈acquired f i,s.term.key=k ∧ earns s.kind=true) ∧
      (p.terms.security=some k → ∃ s∈acquired f i,s.term.key=k ∧ secures s.kind=true) := by
  obtain ⟨r,t,g⟩ := (readback ..).mp ok
  simp only [ready,Bool.and_eq_true,beq_iff_eq,and_assoc] at r
  obtain ⟨_,_,_,u,_,_,_,w,z,a,b⟩ := (issue_iff ..).mp ((cleared_iff ..).mp t).2
  exact ⟨r.2.1,r.2.2.1.trans z.symm,z.trans u,by rw [w],by rw [w],
    by rw [w],by rw [w],a,b,fun k => identifies _ _ k g⟩

theorem documented (v f l x i p) (ok : audit v f l x i=some p)
    (s) (h : s∈live f i) :
    (earns s.kind=true → x.interestTerms=some s.term.key) ∧
    (secures s.kind=true → x.security=some s.term.key ∧
      l.lawKeepsSecurity=Book.statuteHolds s.term ∧
      l.agreementKeepsSecurity=Book.agreementHolds s.term) := by
  have a := ((readback ..).mp ok).1
  have u := (Bool.and_eq_true _ _).mp a |>.2
  have z := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp u).2 s h
  constructor
  · intro e
    simpa [e] using ((Bool.and_eq_true _ _).mp z).1
  · intro e
    simpa [e,Book.grounds_iff] using ((Bool.and_eq_true _ _).mp z).2

theorem sameTransfer (f l x i p id) : audit .quotation f l x i=some p ↔
    ready f l x i=true ∧ (Benefit.Compatible .someValue f ∨ Benefit.Compatible .equivalent f) ∧
    Cession.Third.transfer f l x id=some p ∧ checkedRefs p.terms (acquired f i)=true := by
  rw [readback,Cession.Third.common,cleared_iff,and_assoc]

theorem owner (f i s) (h : s∈acquired f i) :
    s.holder=f.person ∧ ∃ a∈i.entries,
      Attached (Cession.Third.move f f.act.uid) a ∧ Default .together a.term ∧ s.term=a.term := by
  obtain ⟨a,m,d,j,rfl⟩ := (Cession.Bundle.follows ..).mp h
  exact ⟨rfl,a,m,d,j,rfl⟩
end Dogma.Competition.Attach
