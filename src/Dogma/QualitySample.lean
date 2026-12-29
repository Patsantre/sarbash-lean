import Dogma.ConformJoint



set_option autoImplicit false
namespace Dogma.Quality.Sample
open Standard
open Standard.Conform

structure Result where
  event : Event
  reading : Nat
  deriving Repr, DecidableEq

structure Measurement where
  delivery : Key
  debt : Key
  goods : Object
  reading : Nat
  deriving Repr,DecidableEq

abbrev Proof := Item Measurement

def binds (e : Event) (u : Moment) (x : Proof) :=
  x.deal==e.act.deal && x.uid != e.act.uid && x.what.delivery==e.act.uid &&
  x.what.debt==e.act.what.forKey && x.what.goods==e.act.what.object &&
  e.act.time.earlier x.time && x.time.through u

def Linked (e : Event) (u : Moment) (x : Proof) :=
  x.deal=e.act.deal ∧ x.uid≠e.act.uid ∧ x.what.delivery=e.act.uid ∧
  x.what.debt=e.act.what.forKey ∧ x.what.goods=e.act.what.object ∧
  e.act.time.earlier x.time=true ∧ x.time.through u=true

theorem attached (e u x) : binds e u x=true ↔ Linked e u x := by simp [binds,Linked,and_assoc]

structure Inquiry where
  o : Order
  applicable : List (Question Result)
  available : List Result
  v : Fallback

def feasible (i : Inquiry) :=
  i.available.filter fun a => (inspectKind i.o a.event).finished

theorem possible (i a) : a ∈ feasible i ↔
    a∈i.available ∧ Exact .alternative i.o a.event ∧ a.event.received=true ∧
      consistent i.o.atPlace=true := by
  simp [feasible,List.mem_filter,cumulativeExamination,and_assoc]

def compare (i : Inquiry) (e : Event) (u : Moment) (x : Proof) :=
  if binds e u x then Conform.Joint.strong i.v i.applicable (feasible i) ⟨e,x.what.reading⟩
  else Evidence.unknown

def finished (i : Inquiry) (e : Event) (u : Moment) (x : Proof) :=
  (inspectKind i.o e).finished && compare i e u x==Evidence.yes

def Matches (i : Inquiry) (e : Event) (u : Moment) (x : Proof) :=
  Exact .alternative i.o e ∧ e.received=true ∧ consistent i.o.atPlace=true ∧ Linked e u x ∧
  (∃ q,q∈i.applicable) ∧
  ∀ q∈i.applicable, ∃ t r, reach q=.consider (.reached t (.resolved r)) ∧
    Fits i.v (q.interpret t r) ⟨e,x.what.reading⟩

theorem fulfilled (i e u x) : finished i e u x=true ↔ Matches i e u x := by
  cases h : binds e u x <;> simp [finished,Matches,compare,h,cumulativeExamination,← attached,
    Conform.Joint.positive,complete,proper,and_assoc]

theorem deficient (i e u x) : compare i e u x=.no ↔
    Linked e u x ∧
    (∃ q∈i.applicable, grade i.v q (feasible i) ⟨e,x.what.reading⟩=.no) ∧
    ∃ b∈i.available, Exact .alternative i.o b.event ∧ b.event.received=true ∧
      consistent i.o.atPlace=true ∧ ∀ q∈i.applicable,grade i.v q (feasible i) b=.yes := by
  cases h : binds e u x <;> simp [compare,h,←attached,Conform.Joint.rejects,possible,and_assoc]

def report (i : Inquiry) (e : Event) (u : Moment) (x : Proof) :=
  if e.act.time.through u then
    some ((count i.o e u).openAmount,inspectKind i.o e,compare i e u x,finished i e u x)
  else none

theorem accepted (i e u x n z y) : report i e u x=some (n,z,y,true) ↔
    e.act.time.through u=true ∧ (count i.o e u).openAmount=n ∧ inspectKind i.o e=z ∧
    compare i e u x=y ∧ Matches i e u x := by
  simp [report,fulfilled,and_assoc]

end Dogma.Quality.Sample
