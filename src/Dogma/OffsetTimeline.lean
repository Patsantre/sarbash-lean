import Dogma.OffsetFact
import Dogma.OppositeRoles
import Dogma.OffsetHearing



set_option autoImplicit false
namespace Dogma.Plural.Against.Timeline
open Passive
structure Inquiry where
  work : Project
  a : Case
  rule : Offset.Prescription
  loanLimit : Option Moment
  es : List Step
  t : Moment
  loanLaw : Bool := false
  canPrepay : Bool := false

def earlier (a : Case) (e : Step) :=
  match a.said.what.received with
  | none => true
  | some k => e.time.earlier k



def related (q : Inquiry) (e : Step) :=
  let f := q.a.loan.file
  let between := match e.what.act with
    | .paid p k _ n => e.deal==f.deal && e.what.which==f.key &&
        internal f .payers p k && decide (0<n)
    | _ => false
  e.time.through q.t && ((event q.a.loan e).isSome || between || decide (0<forWork q.a q.t e))

def rows (q : Inquiry) := q.es.filter (related q)

def separated (q : Inquiry) (e : Step) :=
  e.uid != q.a.said.uid && e.uid != q.work.delivered.uid &&
    q.a.said.what.received != some e.time &&
    (forWork q.a q.t e == 0 || q.work.delivered.time.earlier e.time)

def clean (q : Inquiry) :=
  q.work.matchesCase q.a && opposing q.a && orderedMail q.a &&
    q.work.delivered.time.through q.t && Trace.ordered (rows q) && (rows q).all (separated q)

theorem gate (q) : clean q=true ↔
    q.work.matchesCase q.a=true ∧ opposing q.a=true ∧
    (∀ k,q.a.said.what.received=some k → q.a.said.time.through k=true) ∧
    q.work.delivered.time.through q.t=true ∧ Trace.Admissible (rows q) ∧
    ∀ e∈rows q,e.uid≠q.a.said.uid ∧ e.uid≠q.work.delivered.uid ∧
      q.a.said.what.received≠some e.time ∧
      (forWork q.a q.t e=0 ∨ q.work.delivered.time.earlier e.time=true) := by
  simp [clean,separated,mail_iff,Trace.ordered_iff,List.all_eq_true,and_assoc]

def shown (q : Inquiry) := Trace.snapshot (rows q) q.a.loan.file.deal q.t
def pre (q : Inquiry) := (shown q).filter (earlier q.a)
def later (q : Inquiry) := (shown q).filter (fun e => !earlier q.a e)
def prior (q : Inquiry) := process q.a.loan (start q.a.loan) (pre q)
def counter (q : Inquiry) := net q.a q.t (q.es.filter (earlier q.a))


def named (q : Inquiry) :=
  let d := Assess.dated .receipt (counter q) q.loanLimit
  match q.a.speaker with
  | .borrower => {d with passive:={d.passive with permittedEarly:=q.loanLaw}}
  | .lender => {d with active:={d.active with permittedEarly:=q.loanLaw}}

def hearing (q : Inquiry) (origin : Moment) : Offset.Hearing.File :=
  let d := named q
  match q.a.speaker with
  | .borrower => {d:=d,bornActive:=q.work.delivered.time,bornPassive:=origin,canPrepay:=q.canPrepay}
  | .lender => {d:=d,bornActive:=origin,bornPassive:=q.work.delivered.time,canPrepay:=q.canPrepay}

def paired (q : Inquiry) :=
  let d := named q
  {d with passive:={d.passive with permittedEarly:=q.canPrepay}}

def applied (q : Inquiry) : Accounts :=
  let z := prior q
  let a := counter q
  let n := if Offset.qualifies {expiry:=q.rule} (paired q) q.t then min z.due (capacity a) else 0
  ⟨if n=0 then z else credit z a.via n,a.price.b.units-n,sum z.credits,n⟩

structure AccountPair where
  debt : Book
  works : Account
  extinguished : Nat
  paidOnLoan : Nat
  paidOnWork : Nat
  deriving Repr, DecidableEq

def answer (q : Inquiry) :=
  let r := applied q
  let y := feePaid q.a q.t q.es
  AccountPair.mk (process q.a.loan r.book (later q))
    (settle (q.a.price.b.units-r.used) y) r.used (received q.a.loan (shown q)) y

def run (q : Inquiry) := if clean q then some (answer q) else none

theorem gives (q z) : run q=some z ↔ clean q=true ∧ z=answer q := by
  cases e : clean q <;> simp [e,run,eq_comm]

theorem recorded (q : Inquiry) :
    (paired q).notice=q.a.said := by
  cases s : q.a.speaker <;> simp [paired,named,Assess.dated,counter,net,s,letter]

def enough (q : Inquiry) :=
  Offset.Eligible {expiry:=q.rule} (paired q) q.t

theorem size {q z} (h : run q=some z) :
    (0<z.extinguished ↔ enough q ∧ 0<(prior q).due ∧ 0<q.a.said.what.amount ∧
      feePaid q.a q.t (q.es.filter (earlier q.a))<q.a.price.b.units) ∧
    (enough q → z.extinguished=min (prior q).due (capacity (counter q))) := by
  obtain ⟨_,rfl⟩ := (gives ..).mp h
  have key : Offset.qualifies {expiry:=q.rule} (paired q) q.t=true ↔ enough q :=
    Offset.qualifies_iff ..
  simp only [answer,applied]
  by_cases i : enough q
  · rw [if_pos (key.mpr i)]
    have pos (x y : Nat) : 0<min x y ↔ 0<x ∧ 0<y := by rw [Nat.min_def]; split <;> omega
    have less (x y : Nat) : 0<x-y ↔ y<x := by omega
    simp [i,capacity,counter,net,pos,less]
  · rw [if_neg (mt key.mp i)]
    simp [i]

theorem delivery {q z} (h : run q=some z) (p : 0<z.extinguished) :
    ∃ k,q.a.said.what.received=some k ∧ q.a.said.time.through k=true ∧
      k.through q.t=true ∧ Offset.Clear {expiry:=q.rule}
        (paired q) k := by
  obtain ⟨_,_,_,_,k,m,a,b,s⟩ := ((size h).1.mp p).1
  rw [recorded] at m a
  exact ⟨k,m,a,b,s⟩

theorem disjoint {q z} (h : run q=some z) (e) (m : 0<forWork q.a q.t e) :
    event q.a.loan e=none := by
  have c := ((gives ..).mp h).1
  have d := ((opposing_iff ..).mp ((gate ..).mp c).2.1).2.2.1
  have j := ((forWork_iff _ _ _ _ m).mp rfl).2.2.1
  simp [event,j,d]
end Dogma.Plural.Against.Timeline
