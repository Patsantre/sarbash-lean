import Dogma.RepairOrder
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair

inductive When where | beginWork | finishWork
  deriving DecidableEq,Repr
def worker (j : Job) :=
  match j.way with
  | .self => j.orderedBy
  | .hire p => p

structure Commission where
  job : Key
  original : Deal
  duty : Key
  customer : Person
  contractor : Person
  object : Subject
  quantity : Nat
  money : Key
  total : Nat
  signedOrBegun : Bool
  deriving DecidableEq,Repr

def mandate (j : Job) : Commission :=
  ⟨j.key,j.deal,j.source,j.orderedBy,worker j,j.item,j.quantity,j.currency,j.amount,true⟩

def opened (r : Rule) (c : Default) (j : Job) (g : Scale)
    (e : Item Commission) (t : Moment) :=
  consider r c j g j.start && e.deal != c.q.debt.deal && e.time==j.start &&
  e.time.through t && e.what==mandate j &&
  EventKeys.disjoint [e] (prior c t) && Trace.ordered (prior c t)

def Open (r : Rule) (c : Default) (j : Job) (g : Scale) (e : Item Commission) (t : Moment) :=
  Proper r c j g j.start ∧ e.deal≠c.q.debt.deal ∧ e.time=j.start ∧ e.time.through t=true ∧
  e.what.job=j.key ∧ e.what.original=j.deal ∧ e.what.duty=j.source ∧
  e.what.customer=j.orderedBy ∧ e.what.contractor=worker j ∧ e.what.object=j.item ∧
  e.what.quantity=j.quantity ∧ e.what.money=j.currency ∧ e.what.total=j.amount ∧
  e.what.signedOrBegun=true ∧ (∀ y∈prior c t,e.uid≠y.uid) ∧ Trace.Admissible (prior c t)

theorem signature (r c j g e t) : opened r c j g e t=true ↔ Open r c j g e t := by
  cases e with
  | mk u d l w =>
    cases w
    simp [Open,opened,mandate,remedy,Trace.ordered_iff,EventKeys.disjoint_iff,and_assoc]

structure Completion where
  job : Key
  worker : Person
  forWhom : Person
  subject : Subject
  quantity : Nat
  made : Bool
  fit : Bool
  accepted : Bool
  deriving DecidableEq,Repr

def needed : Subject → Bool
  | .give _ _ _ m => m
  | _ => false

def reaches (r : Rule) (d : When) (j : Job) (g : Scale) (m : Moment) :=
  j.way != .self || calendar r != .both || d==.beginWork || m.through g.latest

def completed (r : Rule) (d : When) (c : Default) (j : Job) (g : Scale)
    (e : Item Commission) (a : Item Completion) (t : Moment) :=
  opened r c j g e t && e.uid != a.uid && a.deal==e.deal && e.time.earlier a.time &&
    a.time.through t && EventKeys.disjoint [a] (prior c t) &&
    a.what.job==j.key && a.what.worker==worker j && a.what.forWhom==j.orderedBy &&
    a.what.subject==j.item && a.what.quantity==j.quantity &&
    (!needed j.item || a.what.made) && a.what.fit && a.what.accepted && reaches r d j g a.time

def Finished (r : Rule) (d : When) (c : Default) (j : Job) (g : Scale)
    (e : Item Commission) (a : Item Completion) (t : Moment) :=
  Open r c j g e t ∧ e.uid≠a.uid ∧ a.deal=e.deal ∧ e.time.earlier a.time=true ∧
    a.time.through t=true ∧ (∀ y∈prior c t,a.uid≠y.uid) ∧
    a.what.job=j.key ∧ a.what.worker=worker j ∧ a.what.forWhom=j.orderedBy ∧
    a.what.subject=j.item ∧ a.what.quantity=j.quantity ∧
    (needed j.item=true → a.what.made=true) ∧ a.what.fit=true ∧ a.what.accepted=true ∧
    (j.way=.self → calendar r=.both → d=.finishWork → a.time.through g.latest=true)

theorem actual (r d c j g e a t) : completed r d c j g e a t=true ↔ Finished r d c j g e a t := by
  cases h : j.way <;> cases k : calendar r <;> cases d <;> cases b : needed j.item <;>
    simp [completed,Finished,signature,reaches,EventKeys.disjoint_iff,b,h,k,and_assoc]

theorem employer (r d c j g e a t) (h : completed r d c j g e a t=true) :
    a.what.forWhom=c.q.debt.creditor ∧ a.what.subject=c.q.agreed ∧
    a.what.quantity=c.q.debt.units ∧
    ((j.way=.self ∧ a.what.worker=c.q.debt.creditor) ∨
      (∃ p,j.way=.hire p ∧ a.what.worker=p ∧ p≠c.q.debt.debtor ∧ p≠c.q.debt.creditor)) := by
  obtain ⟨⟨u,_⟩,_,_,_,_,_,_,i,w,s,n,_⟩ := (actual ..).mp h
  obtain ⟨_,m,_,_,_,o,_,p,_,_,_,_,_,_,q⟩ := u
  refine ⟨w.trans p,s.trans o,n.trans m.2.2.2.2.2.2.2.1,?_⟩
  rcases q with ⟨v,_⟩|⟨z,v,l,k,_⟩
  · exact .inl ⟨v,by simpa [worker,v,p] using i⟩
  · exact .inr ⟨z,v,by simpa [worker,v] using i,l,k⟩
end Dogma.Redress.Replacement.Repair
