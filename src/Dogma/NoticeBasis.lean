import Dogma.SuretyNotice
import Dogma.AssumptionTests



set_option autoImplicit false
namespace Dogma.Personal.NewParty.Basis
open Assumption Assumption.Protection Exact Life.Surety
open Obligations.DebtAssumption (Decision Mode)

inductive Class where
  | list (xs : List Person)
  | indefinite
  | missing
  deriving Repr, DecidableEq
inductive Statement where | express | inLoan | none
  deriving Repr, DecidableEq
inductive Policy where | clearOnly | inferred
  deriving Repr, DecidableEq
structure Form where
  statement : Statement
  atSigning : Class
  atTransfer : Class
  gave : Moment
  byWhom : Person
  secured : Key
  ref : Obligations.DebtAssumption.Ref Key Person

def groupAt (a : Membership) (w : Form) :=
  match a with | .fixed => w.atSigning | .moving => w.atTransfer

def admits (r : Policy) (w : Form) :=
  w.statement==.express || (r==.inferred && w.statement==.inLoan)

def candidates (a : Membership) (x : Course) (w : Form) : List (Option (List Person)) :=
  match groupAt a w with
  | .list xs => [some xs]
  | .indefinite => [none]
  | .missing => [some [],some [x.notice.incoming]]

def prior (r : Policy) (_x : Course) (w : Form) (xs : Option (List Person)) : Before :=
  ⟨⟨xs,xs,admits r w,w.secured,w.ref.agreement,w.byWhom,w.gave.day⟩,w.gave.pos⟩

structure File where
  debt : Bond
  security : Key
  guarantor : Person
  pact : Pact
  facts : Record
  course : Course
  cut : Moment
  seen : Moment
  approval : Form
  replies : List Answer

def linked (f : File) :=
  let a := f.pact.ref
  let n := f.course.notice
  f.debt.deal==a.contract && f.debt.key==a.debt && f.debt.debtor==a.original &&
  f.debt.creditor==a.creditor && f.security != f.debt.key && f.security==n.security &&
  f.guarantor==n.person && f.guarantor != a.original && f.guarantor != a.creditor &&
  a.agreement==n.transfer && a.incoming==n.incoming && f.cut.through f.seen &&
  f.approval.ref==a && f.approval.secured==n.security && f.approval.byWhom==n.person &&
  ok f.course f.cut

def current (f : File) :=
  f.pact.decide f.facts (Cession.Archive.clock f.cut) (Cession.Archive.clock f.seen)

def verify (f : File) (d : Decision) :=
  linked f && d.finding==.transferred && d.mode != .originalOnly &&
  d.effective==some (Cession.Archive.clock f.course.transfer)

def oldStatus (v : OldReading) (d : Decision) (s : Status) :=
  if d.mode==.replacement then Status.gone else if v==.byPerson then .stays else s

def snapshot (a : Membership) (r : Policy) (v : OldReading) (k : Clock)
    (f : File) (d : Decision) (g : Option (List Person)) :=
  (decision a k f.course f.cut [prior r f.course f.approval g] f.replies).map
    fun status => (oldStatus v d status,status)

def inspect (a : Membership) (r : Policy) (v : OldReading) (k : Clock) (f : File) :=
  (current f).toOption.bind fun d =>
    if verify f d then some ((candidates a f.course f.approval).filterMap (snapshot a r v k f d))
    else none

theorem verified (a r v k f y) :
    inspect a r v k f=some y ↔ ∃ d, current f=.ok d ∧ linked f=true ∧
      d.finding=.transferred ∧ d.mode≠.originalOnly ∧
      d.effective=some (Cession.Archive.clock f.course.transfer) ∧
      (candidates a f.course f.approval).filterMap (snapshot a r v k f d)=y := by
  cases h : current f with
  | error g => simp [inspect,h,Except.toOption]
  | ok d =>
    cases c : verify f d <;> simp [inspect,h,c,Except.toOption]
    all_goals simp only [verify,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at c
    all_goals simp_all [and_assoc]

theorem membership {α β : Type} (xs : List α) (f : α → Option β) (y : β) :
    y∈xs.filterMap f ↔ ∃ x∈xs,f x=some y := by
  induction xs with
  | nil => simp [List.filterMap]
  | cons x xs ih =>
    cases h : f x <;> simp [List.filterMap,h,ih,or_and_right,exists_or,eq_comm]

theorem scope (a r v k f ys old s) (h : inspect a r v k f=some ys) :
    (old,s)∈ys ↔ ∃ d g, current f=.ok d ∧ g∈candidates a f.course f.approval ∧
      decision a k f.course f.cut [prior r f.course f.approval g] f.replies=some s ∧
      old=oldStatus v d s := by
  obtain ⟨d,ok,_,_,_,_,rfl⟩ := (verified ..).mp h
  simp only [membership,snapshot,Option.map_eq_some',Prod.mk.injEq,ok,
    Except.ok.injEq,exists_eq_left]
  constructor
  · rintro ⟨g,u,z,p,l,rfl⟩
    exact ⟨d,g,rfl,u,p,l.symm⟩
  rintro ⟨b,g,rfl,u,p,rfl⟩
  exact ⟨g,u,_,p,rfl,rfl⟩

theorem requiresExpression (a x w g)
    (h : earlier a x (prior .clearOnly x w g)=true) :
    w.statement=.express ∧ ∃ xs, g=some xs ∧ x.notice.incoming∈xs := by
  obtain ⟨e,_,_,_,_,s⟩ := (earlier_iff ..).mp h
  simp [prior,admits] at e
  exact ⟨e,by cases a <;> exact s⟩

theorem oldOnly (d : Decision) (s : Status) :
    oldStatus .byPerson d s ≠ oldStatus .whole d s ↔ d.mode≠.replacement ∧ s≠.stays := by
  cases m : d.mode <;> cases s <;> simp [oldStatus,m]

theorem enough (a r v k f ys) (h : inspect a r v k f=some ys) : ys≠[] := by
  obtain ⟨d,u,b,_,_,_,_⟩ := (verified ..).mp h
  have ordered := (Bool.and_eq_true ..).mp b |>.2
  have someG : ∃ g, g∈candidates a f.course f.approval := by
    unfold candidates
    cases groupAt a f.approval <;> exact ⟨_,List.mem_cons_self ..⟩
  obtain ⟨g,inList⟩ := someG
  have done : ∃ s, decision a k f.course f.cut [prior r f.course f.approval g] f.replies=some s := by
    simp only [decision,ordered,if_true]
    split
    · exact ⟨_,rfl⟩
    split <;> exact ⟨_,rfl⟩
  obtain ⟨s,j⟩ := done
  have m := (scope a r v k f ys (oldStatus v d s) s h).mpr ⟨d,g,u,inList,j,rfl⟩
  intro y; simp [y] at m
end Dogma.Personal.NewParty.Basis
