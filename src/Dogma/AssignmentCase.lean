import Dogma.OffsetBeforeFile
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers
open Cession




structure Docket where
  f : File
  bars : Window.FileBars
  controls : Verified.Controls := {}
  instant : Moment
  known : Moment
  view : Cut.View := .realBefore
  recall : Window.Recall := .alsoAtNotice
  approach : Approach := .regular
  clock : At := .received
  deriving Repr

def policy (x : Docket) : Policy :=
  {scope:=.contract,law:={view:=x.view},approach:=x.approach,clock:=x.clock}

def title (x : Docket) :=
  if Verified.separate x.f && fitsDate x.f then
    assess (policy x) (Verified.scope x.controls x.f) x.f x.instant x.known
  else .error .inconsistent

theorem title_iff (x s) : title x=.ok s ↔
    Verified.separate x.f=true ∧ fitsDate x.f=true ∧
    Valid (policy x) (Verified.scope x.controls x.f) x.f x.instant x.known s := by
  rw [←assess_iff]
  unfold title
  split <;> rename_i h <;> simp [Bool.and_eq_true] at h <;> simp [h]
  exact fun a b _ => Bool.noConfusion ((h a).symm.trans b)


theorem stable (x : Docket) (g : File) (price : x.f.price=g.price)
    (opening : x.f.recordedBirth=g.recordedBirth) : title {x with f:=g}=title x := by
  simp only [title,policy,Verified.separate,Verified.paidKey,fitsDate,byThen,Verified.scope,
    assess,applies,price,opening]

inductive Gap where
  | original | counter | evidence (e : Evidence) | malformed | noBirth | badBirth
  | mailbox (s : Cut.State)
  deriving Repr, DecidableEq


def prepare (x : Docket) : Except Gap (File × Moment) :=
  let f := x.f
  let b := x.bars
  if b.original≠f.price.initial.b then .error .original
  else if b.counter≠f.counter.b then .error .counter
  else if b.complete≠.yes then .error (.evidence b.complete)
  else if !b.xs.all (fun p => p.since.earlier p.untilAt) then .error .malformed
  else if f.recordedBirth.isNone then .error .noBirth
  else if !fitsDate f then .error .badBirth
  else match Cut.boundary f.mail f.price.event.move x.instant with
  | .received u => .ok ({f with freeBefore:=Window.free (Window.lo f) u b.xs},u)
  | s => .error (.mailbox s)

def Ready (x : Docket) (f : File) (u : Moment) :=
  Window.survey x.f x.instant x.bars=some f ∧
  Cut.boundary x.f.mail x.f.price.event.move x.instant=.received u

theorem gate {α : Type} (p : Prop) [Decidable p] (e : Gap) (v : Except Gap α) (a : α) :
    (if p then .error e else v)=.ok a ↔ ¬p ∧ v=.ok a := by
  by_cases h : p <;> simp [h]

theorem prepared (x f u) : prepare x=.ok (f,u) ↔ Ready x f u := by
  have opt (m : Option Moment) : m.isNone=false ↔ m.isSome=true := by cases m <;> simp
  simp only [prepare,gate]
  cases h : Cut.boundary x.f.mail x.f.price.event.move x.instant <;>
    simp [Ready,Window.survey,h,guard,opt,and_assoc]

theorem sameFile (x f u) (h : Ready x f u) :
    f={x.f with freeBefore:=Window.free (Window.lo x.f) u x.bars.xs} ∧ fitsDate x.f=true := by
  obtain ⟨survey,bound⟩ := h
  simp [Window.survey,bound,guard] at survey
  exact ⟨survey.2.symm,survey.1.2.2.2.2.2⟩

def pass (x : Docket) (u : Moment) :=
  Window.allowed x.recall x.view x.bars u x.instant

def act (x : Docket) (n : Item Statement) :=
  (prepare x).map fun a =>
    (Verified.report (policy x) x.controls a.1 n x.instant x.known).map (Window.screen (pass x a.2))

def Posted (x : Docket) (n : Item Statement) (s : Share) (z : Bal) :=
  ∃ f u, Ready x f u ∧
    Window.Clear x.bars.xs x.instant ∧
    (x.view=.realBefore → x.recall=.alsoAtNotice → Window.Clear x.bars.xs u) ∧
    Verified.separate f=true ∧ Verified.fresh f n=true ∧
    Verified.onTime x.controls f n=true ∧ Verified.Within x.controls n ∧
    Record (policy x) (Verified.scope x.controls f) f n x.instant x.known s z

theorem posted (x n s z) :
    act x n=.ok (.ok (.posted s z)) ↔ Posted x n s z := by
  cases h : prepare x with
  | error e => simp [act,Posted,h,←prepared,Except.map]
  | ok a =>
    obtain ⟨f,u⟩ := a
    rw [act,h,Except.map]
    simp [Posted,h,←prepared,Window.screened,pass,
      Window.allowed_iff,Verified.posted_iff,book_iff,and_assoc]

theorem sameTitle (x n s z) (hit : act x n=.ok (.ok (.posted s z))) :
    title x=.ok s ∧
      z.cash+s.prior.b.units+z.left+z.net=x.f.price.initial.b.units ∧
      z.counter+z.net=x.f.counter.b.units ∧ z.left+z.net=s.acquired.b.units ∧
      z.cash=paid x.f.price ∧ 0<z.net ∧ z.net≤n.what.amount ∧
      (z.net=n.what.amount ∨ z.left=0 ∨ z.counter=0) ∧
      reciprocal x.f.counter.b s.acquired.b=false ∧ n.what.toParty≠x.f.counter.b.debtor := by
  obtain ⟨f,u,doc,_,_,safe,_,_,_,good⟩ := (posted ..).mp hit
  have all := account ((book_iff ..).mpr good)
  obtain ⟨eq,legal⟩ := sameFile _ _ _ doc
  subst f
  exact ⟨(title_iff ..).mpr ⟨safe,legal,good.1⟩,all⟩

end Dogma.Offset.Triangle.ByAssignment.Current.Papers
