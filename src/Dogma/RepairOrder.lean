import Dogma.ReplacementTerms
import Dogma.ForeignTender



set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair

structure Default where
  q : Promise
  born : Moment
  miss : Moment
  unit : Key



  history : List (Item Delivery)
  closed : Option Moment
  complete : Bool

def breach (c : Default) : Incident := ⟨c.q.debt,c.miss,.missing⟩
def prior (c : Default) (t : Moment) :=
  c.history.filter fun e => e.time.through t

def creditedAs (b : Bond) (e : Item Delivery) :=
  Actor.Frame.asDebtor {principal:=b,proposal:=e}

def omitted (c : Default) (t : Moment) :=
  c.complete && c.born.through c.q.due && c.q.due.earlier c.miss &&
  c.miss.through t && c.closed.all (fun u => t.earlier u) &&
  Trace.ordered (prior c t) &&
  (prior c t).all (fun e => !(c.q.debt.direct (creditedAs c.q.debt e)))

def Missing (c : Default) (t : Moment) :=
  c.complete=true ∧ c.born.through c.q.due=true ∧ c.q.due.earlier c.miss=true ∧
  c.miss.through t=true ∧ (∀ u,c.closed=some u → t.earlier u=true) ∧
  Trace.Admissible (prior c t) ∧
  ∀ e∈c.history,e.time.through t=true → ¬Qualifies c.q.debt (creditedAs c.q.debt e)

theorem noPerformance (c t) : omitted c t=true ↔ Missing c t := by
  cases k : c.closed <;> simp [Missing,omitted,Option.all,k,List.all_eq_true,prior,
    Trace.ordered_iff,List.mem_filter,←Bool.not_eq_true,direct_iff,and_assoc]

structure Job where
  key : Key
  source : Key
  deal : Deal
  orderedBy : Person
  item : Subject
  quantity : Nat
  way : Route
  start : Moment
  currency : Key
  amount : Nat
  deriving Repr,DecidableEq

structure Scale where
  deal : Deal
  source : Key
  item : Subject
  quantity : Nat
  currency : Key
  latest : Moment
  highest : Nat
  deriving Repr,DecidableEq

inductive Rule where | synopsis | text (time : Term)
  deriving Repr,DecidableEq

def calendar : Rule → Term
  | .synopsis => .hiredOnly
  | .text s => s

def form (c : Default) (j : Job) (g : Scale) :=
  c.q.debt.key==g.source && c.q.debt.deal==g.deal && c.q.agreed==g.item &&
    c.q.debt.units==g.quantity && c.unit==g.currency && c.miss.through g.latest &&
    j.key != c.q.debt.key && j.quantity==c.q.debt.units && j.currency==c.unit &&
    (j.way != .self || j.amount==0)

def Form (c : Default) (j : Job) (g : Scale) :=
  c.q.debt.key=g.source ∧ c.q.debt.deal=g.deal ∧ c.q.agreed=g.item ∧
    c.q.debt.units=g.quantity ∧ c.unit=g.currency ∧ c.miss.through g.latest=true ∧
    j.key≠c.q.debt.key ∧ j.quantity=c.q.debt.units ∧ j.currency=c.unit ∧
    (j.way=.self → j.amount=0)

theorem enough (c j g) : form c j g=true ↔ Form c j g := by
  cases u : j.way <;> simp [form,Form,u,and_assoc]

def proposal (r : Rule) (c : Default) (j : Job) (g : Scale) : Proposal :=
  ⟨j.key,j.deal,j.source,j.orderedBy,j.item,j.start,j.way,c.q.limits,
    j.start.through g.latest,r==.synopsis || decide (j.amount≤g.highest)⟩

def consider (r : Rule) (c : Default) (j : Job) (g : Scale) (t : Moment) :=
  omitted c t && form c j g && c.miss.earlier j.start &&
  available (calendar r) c.q (breach c) (proposal r c j g) t

def RouteOK (r : Rule) (c : Default) (j : Job) (g : Scale) :=
  (j.way=.self ∧ (calendar r=.hiredOnly ∨ j.start.through g.latest=true)) ∨
    ∃ w,j.way=.hire w ∧ w≠c.q.debt.debtor ∧ w≠c.q.debt.creditor ∧
      j.start.through g.latest=true ∧ (r=.synopsis ∨ j.amount≤g.highest)

def Proper (r : Rule) (c : Default) (j : Job) (g : Scale) (t : Moment) :=
  Missing c t ∧ Form c j g ∧ c.miss.earlier j.start=true ∧
  c.q.debt.debtor≠c.q.debt.creditor ∧ 0<c.q.debt.units ∧ j.item=c.q.agreed ∧
  c.q.debt.conduct=.doAct ∧ j.orderedBy=c.q.debt.creditor ∧
  j.deal=c.q.debt.deal ∧ j.source=c.q.debt.key ∧
  target j.item=some c.q.debt.object ∧ Second true j.item ∧
  j.start.through t=true ∧ c.q.limits=[] ∧ RouteOK r c j g

theorem remedy (r c j g t) : consider r c j g t=true ↔ Proper r c j g t := by
  simp only [consider,Bool.and_eq_true,noPerformance,enough,controls,Proper,and_assoc]
  have a (x y : Moment) (p : x.earlier y=true) : x.through y=true := by
    simp [Moment.earlier,Moment.through_iff] at p ⊢; omega
  simp [Can,RouteOK,breach,proposal,text397,and_assoc]
  intro v _ e _ _ _
  simp [a _ _ v.2.2.1,a _ _ e]

theorem hired (r c j g t p) (h : consider r c j g t=true) (z : j.way=.hire p) :
    p≠c.q.debt.debtor ∧ p≠c.q.debt.creditor ∧
    j.start.through g.latest=true ∧ (r=.synopsis ∨ j.amount≤g.highest) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,b⟩ := (remedy ..).mp h
  simpa [RouteOK,z] using b

def answers (r c j) (gs : List Scale) (t : Moment) :=
  Evidence.conclude gs fun g => consider r c j g t

theorem assessed (r c j gs t) :
    (answers r c j gs t).allows true=true ↔ ∃ g∈gs,Proper r c j g t := by
  simp [answers,Evidence.conclude_iff,remedy]

end Dogma.Redress.Replacement.Repair
