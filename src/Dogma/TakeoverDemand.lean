import Dogma.TakeoverStart
import Dogma.SecondaryTriangle




set_option autoImplicit false
namespace Dogma.Assumption.Takeover
open Secondary Secondary.Means.Instant Secondary.Means.Instant.Presentation
open Offset

def dateOf (a : Docket) := a.relation.opened

def afterEntry (a : Docket) (i : Register.Event) :=
  (dateOf a).through i.time && match i.what with
    | .payment _ => true
    | .delivery k _ => (a.papers k).any (fun y => (dateOf a).through y.time)

def LaterAct (a : Docket) (i : Register.Event) :=
  (dateOf a).through i.time=true ∧
    ∀ k p,i.what=.delivery k p → ∃ y,a.papers k=some y ∧ (dateOf a).through y.time=true

theorem whenAct (a i) : afterEntry a i=true ↔ LaterAct a i := by
  cases g : i.what with
  | payment y => simp [afterEntry,LaterAct,g]
  | delivery k p => cases h : a.papers k <;> simp [afterEntry,LaterAct,g,h,Option.any]

def belongs (x : Case) (a : Docket) (t : Moment) :=
  start x a.history.request.time==some (dateOf a) &&
    a.relation==switched x (dateOf a) && a.facts.birth.through (dateOf a) &&
    a.history.request.time.through t &&
    effective x.scope x.text x.signed t==some (dateOf a) &&
    (Register.through a.entries t).all (afterEntry a)
def Chain (x : Case) (a : Docket) (t : Moment) :=
  Opened x a.history.request.time (dateOf a) ∧
    a.relation=switched x (dateOf a) ∧ a.facts.birth.through (dateOf a)=true ∧
    a.history.request.time.through t=true ∧
    Made x.scope x.text x.signed t (dateOf a) ∧
    ∀ i∈a.entries,i.time.through t=true → LaterAct a i

theorem linked (x a t) : belongs x a t=true ↔ Chain x a t := by
  simp [belongs,Chain,started,List.all_eq_true,Register.through,List.mem_filter,whenAct,made,and_assoc]


theorem twoOnly (x : Case) (t d : Moment) (h : Made x.scope x.text x.signed t d) :
    ∀ m∈x.signed,m.text=x.text → m.time.through t=true →
       m.who=x.text.ref.creditor ∨ m.who=x.text.ref.incoming := by
  intro m l e u
  have g := h.2.2.1 m.who ((matchesText ..).mpr ⟨m,l,e,u,rfl⟩)
  simpa [pact,Obligations.DebtAssumption.Agreement.participants] using g
theorem remains (x a t) (h : Chain x a t) :
    ∀ m∈x.signed,m.text=x.text → m.time.through t=true →
       m.who=x.text.ref.creditor ∨ m.who=x.text.ref.incoming :=
  twoOnly x t (dateOf a) h.2.2.2.2.1

def consider (x : Case) (v : View) (a : Docket) (d : Presentation.Demand) (complete : Evidence) :=
  if belongs x a d.time then Prefix.reviewAt v a d complete else none

theorem review (x v a d f e) : consider x v a d f=some (.assessed e) ↔
    Chain x a d.time ∧ Prefix.Valid a d f ∧ 0<(Prefix.opening a).openAmount ∧
      a.history.request.what.amount≤(Prefix.opening a).openAmount ∧
      examine v (Prefix.residual a) d=some e := by
  cases h : belongs x a d.time <;> simp [consider,←linked,h,Prefix.current]

theorem admits (x v a d f e) (h : consider x v a d f=some (.assessed e)) :
    e.allows true=true ↔
    ∃ c n,Secondary.Means.Instant.Permitted v (Prefix.residual a) d.time c n ∧ d.what.amount≤n :=
  Prefix.admission _ _ _ _ _ ((Prefix.current ..).mpr ((review ..).mp h).2)

def grant (x : Case) (c : Triangle.Claim) :=
  if belongs x c.file c.demand.time then Triangle.hearClaim c else none

theorem path (x c r) : grant x c=some r ↔ Chain x c.file c.demand.time ∧ Triangle.Reviewed c r := by
  cases h : belongs x c.file c.demand.time <;> simp [grant,←linked,h,Triangle.hearing]

theorem addressedTo (x c r) (h : grant x c=some r) :
    let a := c.file
    let first := a.history.request
    let next := c.demand
    (dateOf a).through first.time=true ∧ first.time.earlier next.time=true ∧
    first.what.debtor=x.text.ref.incoming ∧ first.what.creditor=x.text.ref.creditor ∧
    next.what.against=x.text.ref.original ∧ next.what.sender=x.text.ref.creditor ∧
    first.what.key=x.text.ref.debt ∧ next.what.debt=first.what.key ∧
    next.what.principalCall=first.uid ∧ 0<next.what.amount ∧
      (Prefix.opening a).credited+r.booked.principalLeft+r.booked.cash+r.booked.net=
        x.text.subject.units := by
  obtain ⟨⟨u,k,_⟩,w⟩ := (path ..).mp h
  have p := (Triangle.hearing ..).mpr w
  obtain ⟨one,two,_,_,_,num,z⟩ := Triangle.identity p
  obtain ⟨n,_,_,book,_⟩ := Triangle.bound p
  have source := ((Prefix.current ..).mp w.1).1.2.1
  obtain ⟨d,_,_,a⟩ := (Prefix.initial ..).mp source
  obtain ⟨_,key,credit,main,_,_,_,next,_⟩ := (addressed_iff ..).mp a
  obtain ⟨j,b,g,atTime,_⟩ := follows _ _ _ ((started ..).mpr u)
  have f := u.2.1.1.1
  rw [k] at credit main one two key z book
  exact ⟨atTime,next,main.symm.trans b,credit.symm.trans g,two.trans j,one.trans g,
    key.trans f,z.trans key.symm,num,n,book⟩

theorem shortfall (x c r) (h : grant x c=some r) :
    max r.canOffset r.canDebit < min r.refusedOrLate r.booked.principalLeft := by
  obtain ⟨_,w⟩ := (path ..).mp h
  have u := (Triangle.bound ((Triangle.hearing ..).mpr w)).1
  obtain ⟨_,⟨_,a,l⟩,n,f,q⟩ := w
  apply Nat.lt_of_not_ge
  intro enough
  have z := barrier _ _ _ _ a _ _ l enough n f
  omega
theorem refusedOrSilent (x c r) (h : grant x c=some r) :
    let t := c.demand.time
    let u := visibleHistory c.file.history t
    let amount := c.demand.what.amount
    (∃ last,u.request.what.deadline=some last ∧ last.earlier t=true ∧
      ¬∃ e d,u.answer=some e ∧ e.what.received=some d ∧ d.through last=true) ∨
    (∃ e d,u.answer=some e ∧ e.what.received=some d ∧ d.earlier t=true ∧
      amount≤e.what.refused) := by
  obtain ⟨_,w⟩ := (path ..).mp h
  have pos := (Triangle.bound ((Triangle.hearing ..).mpr w)).1
  obtain ⟨q,⟨_,a,l⟩,n,f,d⟩ := w
  obtain ⟨_,_,_,_,i,_,rfl⟩ := (found_iff _ _ _ _ a _ _).mp l
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,u⟩ := i
  have lim := (Prefix.claimBounds _ _ _ _ _ q rfl).2.1
  have left := (((Prefix.bookkeeping _ _ _ _ _ q _ _ _ a l).2.2) n f).2.1
  have p := Nat.le_trans d left
  change c.demand.what.amount≤_ at p
  apply (schedule_iff .receipt (visibleHistory c.file.history c.demand.time)
    c.demand.time c.demand.what.amount lim pos).mp
  exact u.symm ▸ p
end Dogma.Assumption.Takeover
