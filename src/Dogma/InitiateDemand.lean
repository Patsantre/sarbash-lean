import Dogma.DemandUnified
import Dogma.RemainingCredit



set_option autoImplicit false
namespace Dogma.DefaultTime.Initiative
open DemandTime Redress

structure File where
  c : Case
  terms : Terms
  reasonableEnd : Moment
  requests : List (Item Call)
  complete : Bool
  deriving Repr, DecidableEq

def known (f : File) (t : Moment) := f.requests.filter fun a => a.time.through t
def thenCase (f : File) (t : Moment) :=
  {f.c with cut:=t,paid:=f.c.paid.filter (fun p => p.time.through t)}

def visible (f : File) (t : Moment) :=
  f.c.blocked.filter fun a => a.fromTime.through t

def separate (f : File) (t : Moment) (k : Key) :=
  ((known f t).all fun a => a.uid != k) &&
  ((thenCase f t).paid.all fun p => p.uid != k)
def distinctId (f : File) (t : Moment) (k : Key) :=
  separate f t k && (visible f t).all fun a =>
    match a.response with
    | .refusal e _ => e.act.uid != k
    | _ => true

def agrees (a b : Block) :=
  match a.response,b.response with
  | .refusal e x, .refusal g z =>
    if e.act.uid=g.act.uid then
      e==g && x==z && a.key==b.key && a.deal==b.deal &&
        a.debtor==b.debtor && a.creditor==b.creditor &&
        (a.fromTime != b.fromTime || a.cured==b.cured)
    else e.act.time != g.act.time
  | _,_ => true

def compatible (f : File) (t : Moment) :=
  (visible f t).all fun a =>
    ((visible f t).all fun b => agrees a b) &&
    match a.response with
    | .refusal e _ => e.act.time.through a.fromTime && !e.received &&
        separate f t e.act.uid && (thenCase f t).paid.all (fun p => p.time != e.act.time)
    | _ => true

def sane (f : File) (t : Moment) :=
  let xs := known f t
  let ps := (thenCase f t).paid
  compatible f t && f.complete && t.through f.c.cut && f.c.claim.debtor != f.c.claim.creditor &&
    Trace.ordered xs && Trace.ordered ps && xs.all fun a =>
      a.what.received.all (fun u => a.time.through u) && ps.all fun p => p.uid != a.uid


def power (s : Silence) (v : Clock) (f : File) (t : Moment) :=
  if sane f t then
    some (insist s f.c.claim v f.terms t f.reasonableEnd (known f t) && openDebt (thenCase f t))
  else none

theorem entitlement (s v f t) : power s v f t=some true ↔
    sane f t=true ∧ Open (thenCase f t) ∧ f.terms.clause.fixed=none ∧
    (f.terms.clause.form=.unscheduled ∨ f.terms.clause.form=.demand) ∧
    f.terms.excludeInitiative=none ∧ f.reasonableEnd.earlier t=true ∧
    ¬∃ m, Started f.c.claim (clock v f.terms) (if s=.still then t else f.reasonableEnd)
      (known f t) m := by
  cases h : sane f t
  · simp [power,h]
  · have k := h
    simp only [sane,Bool.and_eq_true,Trace.ordered_iff] at k
    simp [power,h,insist_iff,open_iff,k.1.1.2,and_assoc,and_comm,and_left_comm]

def sentByDebtor (s v f) (y : Item Call) :=
  power s v f y.time==some true && distinctId f y.time y.uid &&
    directed {f.c.claim with debtor:=f.c.claim.creditor,creditor:=f.c.claim.debtor} y

theorem exercise (s v f y) : sentByDebtor s v f y=true ↔
    power s v f y.time=some true ∧ distinctId f y.time y.uid=true ∧
    Directed {f.c.claim with debtor:=f.c.claim.creditor,creditor:=f.c.claim.debtor} y := by
  simp [sentByDebtor,directed_iff,and_assoc]

theorem onDate (v f y) (h : sentByDebtor .still v f y=true) :
    ask v (thenCase f y.time) f.terms f.reasonableEnd (known f y.time) y=true := by
  obtain ⟨p,_,d⟩ := (exercise ..).mp h
  have k : insist .still f.c.claim v f.terms y.time f.reasonableEnd (known f y.time)=true ∧
      Open (thenCase f y.time) := by
    cases a : sane f y.time <;> simp [power,a,open_iff] at p
    exact p
  exact (ask_iff ..).mpr ⟨d,(Moment.through_iff ..).mpr (Or.inr ⟨rfl,Nat.le_refl _⟩),k⟩

def nowCase (f : File) := thenCase f f.c.cut

def follows (f : File) (y : Item Call) (m : Moment) (a : Block) :=
  m.through a.fromTime &&
  match a.response with
  | .ignored => false
  | .refusal e _ => m.through e.act.time && e.act.time.through a.fromTime &&
      e.act.uid != y.uid && separate f f.c.cut e.act.uid && !e.received && violation (nowCase f) a
  | .omission _ needed => needed

inductive Test where | simple | chapterV
  deriving Repr, DecidableEq

def failure (r : Test) (s v) (f : File) (y : Item Call) (a : Block) :=
  sentByDebtor s v f y && sane f f.c.cut && distinctId f f.c.cut y.uid &&
    decide (a∈f.c.blocked) && y.what.received.any (fun m => follows f y m a) &&
    active f.c.claim f.c.cut a && openDebt (nowCase f) &&
    (r==.simple || Cooperate.current true (nowCase f) a)

theorem source (r s v f y a) : failure r s v f y a=true ↔
    sentByDebtor s v f y=true ∧ sane f f.c.cut=true ∧ distinctId f f.c.cut y.uid=true ∧
    a∈f.c.blocked ∧ (∃ m,y.what.received=some m ∧ follows f y m a=true) ∧
    Current f.c.claim f.c.cut a ∧ Open (nowCase f) ∧
    (r=.simple ∨ Cooperate.current true (nowCase f) a=true) := by
  cases h : y.what.received <;>
    simp [failure,h,Option.any,active_iff,open_iff,and_assoc]

theorem consistent (r s v f y a) (h : failure r s v f y a=true)
    (b g : Block) (hb : b∈visible f f.c.cut) (hg : g∈visible f f.c.cut)
    (e u p q) (x : b.response=.refusal e p) (z : g.response=.refusal u q)
    (same : e.act.uid=u.act.uid) :
    e=u ∧ p=q ∧ b.key=g.key ∧ b.deal=g.deal ∧ b.debtor=g.debtor ∧
    b.creditor=g.creditor ∧ (b.fromTime=g.fromTime → b.cured=g.cured) := by
  have k := ((source ..).mp h).2.1
  simp only [sane,Bool.and_eq_true] at k
  have c : compatible f f.c.cut=true := k.1.1.1.1.1.1
  have d := List.all_eq_true.mp ((Bool.and_eq_true ..).mp (List.all_eq_true.mp c b hb)).1 g hg
  by_cases q : b.fromTime=g.fromTime <;> simpa [agrees,x,z,same,and_assoc,q] using d

theorem strict (s v f y a) (h : failure .chapterV s v f y a=true) :
    failure .simple s v f y a=true ∧ Mora (nowCase f) := by
  obtain ⟨b,c,d,m,n,k,l,w⟩ := (source ..).mp h
  have e := w.resolve_left (by decide)
  refine ⟨(source ..).mpr ⟨b,c,d,m,n,k,l,Or.inl rfl⟩,Cooperate.ready true _ ?_⟩
  exact List.any_eq_true.mpr ⟨a,m,e⟩
open Redress.Delay



def shield (s v f y a start due p stop) :=
  if failure .chapterV s v f y a then
    RemainingCredit.certified true (nowCase f) start due a p stop
  else none

theorem protects (s v f y a start due p stop z)
    (h : shield s v f y a start due p stop=some z) (need : f.c.noOtherWay=true)
    (n : Nat) (mem : p.lo≤n ∧ n<p.hi) (t : Moment)
    (afterReply : f.c.cut.through t=true) (beforeEnd : t.earlier stop=true) :
    power s v f y.time=some true ∧ Mora (nowCase f) ∧
    lateDebt z n t=false ∧ ForcedUse.use .status z n t=false ∧
    ForcedUse.sanction z n t true=false := by
  unfold shield at h
  split at h
  · rename_i h1
    have a1 := ((source ..).mp h1).1
    exact ⟨((exercise ..).mp a1).1,(strict _ _ _ _ _ h1).2,
      RemainingCredit.during h need n mem t afterReply beforeEnd⟩
  · contradiction
end Dogma.DefaultTime.Initiative
