import Dogma.AssignmentCase
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers
open Cession

def Opportunity (x : Docket) (u : Moment) :=
  ∃ t, Window.Eligible x.f t ∧ t.earlier u=true ∧ Window.Clear x.bars.xs t

def SourceDate (x : Docket) (u : Moment) :=
  let b := x.f.basis
  let a := x.f.arose
  match x.view with
  | .realBefore => b.earlier u=true ∧ a.earlier u=true ∧ Opportunity x u
  | .list321 => b.earlier u=true
  | .words322 => b.through u=true
  | .codeStrict => b.earlier u=true ∧ a.through u=true
  | .codeInclusive => b.through u=true ∧ a.through u=true

def AtNotice (x : Docket) (u : Moment) :=
  x.f.basis.through x.f.arose=true ∧
  (∀ k,x.f.counter.term=.on k → x.f.arose.through k=true) ∧
  x.f.arose.through x.instant=true ∧ ready x.f.counter x.instant=true ∧
  u.through x.instant=true ∧ Cut.Prior x.f.counter.term u ∧ SourceDate x u ∧
  (x.view=.realBefore → x.f.price.initial.terms.due.earlier u=true ∨
    x.f.mayPay=true ∧ (byThen x.f).earlier u=true)

theorem origin (x f u) (h : Ready x f u) :
    Cut.Origin x.view (proof f) u ↔ SourceDate x u := by
  obtain ⟨rfl,_⟩ := sameFile _ _ _ h
  cases k : x.view <;> simp [Cut.Origin,SourceDate,proof,k,Window.interval,Opportunity]

theorem time (x f u) (h : Ready x f u) :
    timing (policy x).law f (Cut.boundary f.mail f.price.event.move x.instant) x.instant=.yes ↔
    AtNotice x u := by
  have g := origin _ _ _ h
  have doc := h.2
  obtain ⟨rfl,ok⟩ := sameFile _ _ _ h
  simp only [policy,timing_iff,doc,Cut.pass,Cut.ordered_iff,g,AtNotice]
  simp [Cut.current,proof,ready,byThen,fitsDate] at ok ⊢
  simp only [proof] at g
  simp [g,ok,and_assoc,or_comm]


def Permitted (x : Docket) (n : Item Statement) (s : Share) (z : Bal) :=
  ∃ f u, Ready x f u ∧ AtNotice x u ∧ Window.Clear x.bars.xs x.instant ∧
    (x.view=.realBefore → x.recall=.alsoAtNotice → Window.Clear x.bars.xs u) ∧
    Verified.separate x.f=true ∧ Verified.fresh x.f n=true ∧
    Verified.onTime x.controls x.f n=true ∧ Verified.Within x.controls n ∧
    Valid (policy x) (Verified.scope x.controls x.f) x.f x.instant x.known s ∧
    (x.clock=.received ∨ x.f.arose.through n.time=true) ∧
    Links x.f s n ∧ n.what.received=some x.instant ∧
    Hearing.verdict {} (original x.f s n) x.instant=.yes ∧
    Consumed (start x.f s) z n.what.amount

theorem authorized (x n s z) : act x n=.ok (.ok (.posted s z)) ↔ Permitted x n s z := by
  rw [posted,Posted,Permitted]
  apply exists_congr;intro f
  apply exists_congr;intro u
  apply and_congr_right;intro h
  unfold Record Conditions
  rw [time x f u h]
  obtain ⟨rfl,_⟩ := sameFile _ _ _ h
  constructor
  · rintro ⟨a,b,c,d,e,g,j,k,⟨l,m,t,w⟩,u⟩
    exact ⟨t,a,b,c,d,e,g,j,k,l,m,w,u⟩
  · rintro ⟨t,a,b,c,d,e,g,j,k,l,m,w,u⟩
    exact ⟨a,b,c,d,e,g,j,k,⟨l,m,t,w⟩,u⟩

theorem earliest (x n s z) (ok : act x n=.ok (.ok (.posted s z))) :
    ∃ u,Cut.At x.f.mail x.f.price.event.move x.instant u ∧
      (∀ e,Cut.At x.f.mail x.f.price.event.move x.instant e → u.through e=true) ∧
      Cut.Prior x.f.counter.term u ∧ SourceDate x u ∧
      (x.view=.realBefore → Opportunity x u) ∧
      Window.Clear x.bars.xs x.instant ∧
      (x.view=.realBefore → x.recall=.alsoAtNotice → Window.Clear x.bars.xs u) := by
  obtain ⟨_,u,h,⟨_,_,_,_,_,term,src,_⟩,now,then_,_⟩ := (authorized ..).mp ok
  obtain ⟨_,_,a,b⟩ := (Cut.date ..).mp h.2
  refine ⟨u,a,b,term,src,?_,now,then_⟩
  intro real
  simp only [SourceDate,real] at src
  exact src.2.2

theorem computed (x : Docket) (n b) :
    act {x with f:={x.f with freeBefore:=b}} n=act x n := rfl

end Dogma.Offset.Triangle.ByAssignment.Current.Papers
