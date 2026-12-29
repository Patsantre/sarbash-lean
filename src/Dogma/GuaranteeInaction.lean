import Dogma.GuaranteeMaturity
import Dogma.GuaranteeReason


set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Inaction
open Maturity (File docket)
structure PauseRecord where
  id : Key
  doc : Key
  claim : Key
  orderedBy : Person
  began : Moment
  days : Nat
  actual : Evidence
  inventory : Evidence

structure Loss where
  incident : Key
  pause : Key
  byWhom : Person
  asset : Asset
  full : Nat
  credit : Nat
  causation : Option Bool

def parties (x : File) : Roles :=
  let g := x.copy.sent.text
  ⟨g.id,x.request.main.demand,g.parties.guarantor,g.parties.named,g.parties.principal⟩
def recorded (x : File) (a : PauseRecord) :=
  let p := parties x
  a.actual==Evidence.yes && a.inventory==Evidence.yes &&
    a.id != p.request && a.doc==p.doc && a.claim==p.request && a.orderedBy==p.issuer &&
    a.began==x.start && a.days==x.duration &&
    Maturity.live x x.start && Maturity.reviewed x
def taken (x : File) (a : PauseRecord) := recorded x a && Maturity.inWindow x

def names (x : File) (a : PauseRecord) (t : Moment) (e : Item Loss) :=
  Maturity.distinct x t && x.paid.all (fun p => !p.time.through t || (p.uid != a.id && p.uid != e.uid)) &&
    Trace.ordered (x.paid.filter fun p => p.time.through t)
def concerned (x : File) (a : PauseRecord) (t : Moment) (e : Item Loss) :=
  names x a t e && e.deal==a.doc && e.what.pause==a.id && e.what.asset==x.copy.sent.text.object &&
    e.uid != a.id && e.uid != a.claim && e.time.through t &&
    running (Docket.suspension (docket x)) e.time && Maturity.live x e.time &&
    (Maturity.close x e.time).any (fun z => decide (0<z.onDemand)) &&
    decide (e.what.credit≤e.what.full)
def observed (x : File) (a : PauseRecord) (t : Moment) (e : Item Loss) :=
  if taken x a && concerned x a t e then
    (Docket.assess (docket x)).map fun z =>
      payLoss (parties x) z.1 e.what.byWhom e.what.causation e.what.full e.what.credit
  else none

theorem actual (x a) : taken x a=true ↔
    let p := parties x
    a.actual=.yes ∧ a.inventory=.yes ∧ a.id≠p.request ∧ a.doc=p.doc ∧
    a.claim=p.request ∧ a.orderedBy=p.issuer ∧ a.began=x.start ∧ a.days=x.duration ∧
    Maturity.live x x.start=true ∧ Maturity.reviewed x=true ∧ Maturity.inWindow x=true := by simp [taken,recorded,and_assoc]

theorem aligned (x a t e z) (h : observed x a t e=some z) :
    Maturity.inWindow x=true ∧ Maturity.distinct x t=true ∧
      (∀ p ∈ x.paid, p.time.through t=true → p.uid≠a.id ∧ p.uid≠e.uid) ∧
      Trace.Admissible (x.paid.filter fun p => p.time.through t) := by
  unfold observed at h
  split at h
  · rename_i ok
    have k (p q : Bool) : (!p || q)=true ↔ (p=true → q=true) := by cases p <;> simp
    simp only [taken,concerned,names,Bool.and_eq_true,List.all_eq_true,k,
      bne_iff_ne,Trace.ordered_iff,and_assoc] at ok
    exact ⟨ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1⟩
  · contradiction

theorem compensable (x a t e p n) : observed x a t e=some [1,p,n] ↔
    taken x a=true ∧ concerned x a t e=true ∧
    (∃ k, Docket.assess (docket x)=some (.no,k)) ∧
    (e.what.byWhom=(parties x).named ∨ e.what.byWhom=(parties x).principal) ∧
    0<e.what.full ∧ e.what.causation=some true ∧ e.what.byWhom=p ∧ e.what.full-e.what.credit=n := by
  cases i : Docket.assess (docket x) with
  | none => simp [observed,i]
  | some z =>
    obtain ⟨s,k⟩ := z
    cases u : taken x a <;> cases v : concerned x a t e <;>
      simp [observed,u,v,i,loss_iff,and_assoc,and_left_comm,and_comm]

def both (x : File) (a : PauseRecord) (t : Moment) (e f : Item Loss) :=
  if e.uid != f.uid && e.what.incident != f.what.incident &&
     e.what.byWhom==(parties x).named && f.what.byWhom==(parties x).principal
  then some (observed x a t e,observed x a t f)
  else none
theorem two (x a t e f u v) : both x a t e f=some (u,v) ↔
    e.uid≠f.uid ∧ e.what.incident≠f.what.incident ∧ e.what.byWhom=(parties x).named ∧
    f.what.byWhom=(parties x).principal ∧ observed x a t e=u ∧ observed x a t f=v := by
  unfold both
  split <;> simp_all [and_assoc]
end Dogma.Guarantee.Pause.Inaction
