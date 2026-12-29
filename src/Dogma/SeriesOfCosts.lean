import Dogma.PairPublic
set_option autoImplicit false
namespace Dogma.Repeat.Common.Series
open Life Life.Ledger Mixed Revision Integrated

structure File where
  discharge : EventId
  letter : Pair.Letter
  costs : List Pair.Cost
  plan : Plan
  unit : Pair.Unit
  deriving Repr, DecidableEq

def info (f : File) (q : Pair.Cost) : Supplement :=
  ⟨f.discharge,q.source,f.letter.sent,f.letter.delivered,q.avertible,q.noDemand⟩




def outlay (k : Person) (d : Duty) (e : Event) : Bool :=
  before d.paid e && d.paid.debt==e.debt &&
  match e.fact with
  | .paid p a w n => p==d.surety && a==k && w==d.debtor && decide (0<n)
  | _ => false

def sources (z : Integrated.Report) (d : Duty) :=
  let book := z.answer.principal.book
  ((book.entries.map Line.event).filter (outlay book.terms.creditor d)).map Event.id

theorem required (z d j) :
    j ∈ sources z d ↔ ∃ l ∈ z.answer.principal.book.entries,
      l.event.id=j ∧ before d.paid l.event=true ∧ d.paid.debt=l.event.debt ∧
      ∃ n, 0<n ∧ l.event.fact=.paid d.surety z.answer.principal.book.terms.creditor d.debtor n := by
  have cash (e k) : outlay k d e=true ↔ before d.paid e=true ∧ d.paid.debt=e.debt ∧
      ∃ n, 0<n ∧ e.fact=.paid d.surety k d.debtor n := by
    cases h : e.fact <;> simp [outlay,h,and_assoc]
    intro _ _
    exact ⟨fun ⟨p,q,r,t⟩ => ⟨_,t,p,q,r,rfl⟩,fun ⟨_,t,p,q,r,e⟩ => ⟨p,q,r,e.symm ▸ t⟩⟩
  simp only [sources,List.mem_map,List.mem_filter,cash]
  constructor
  · rintro ⟨_,⟨⟨l,h,rfl⟩,p⟩,k⟩
    exact ⟨l,h,k,p⟩
  rintro ⟨l,h,k,p⟩
  exact ⟨_,⟨⟨l,h,rfl⟩,p⟩,k⟩

inductive Fault where
  | noDuty
  | empty
  | need (ordered : List EventId)
  | unreadable (id : EventId) (issue : Problem)
  deriving Repr, DecidableEq

def trace (z : Integrated.Report) (f : File) :
    List Pair.Cost → Except Fault (List History)
  | [] => .ok []
  | c::tail =>
    match extract z (info f c) with
    | .error e => .error (.unreadable c.source e)
    | .ok a => (trace z f tail).map (fun ls => Common.collect z (info f c) a::ls)

inductive Attached (z : Integrated.Report) (f : File) :
    List Pair.Cost → List History → Prop where
  | nil : Attached z f [] []
  | cons {c cs h t} (first : Pair.From z (info f c) h)
      (next : Attached z f cs t) : Attached z f (c::cs) (h::t)

theorem read_iff (z f cs hs) :
    trace z f cs=.ok hs ↔ Attached z f cs hs := by
  induction cs generalizing hs with
  | nil =>
    constructor
    · simp only [trace,Except.ok.injEq]; rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons c cs ih =>
    constructor
    · rw [trace]
      cases p : extract z (info f c) with
      | error => exact nofun
      | ok e =>
        cases q : trace z f cs with
        | error => exact nofun
        | ok t =>
          intro r
          cases r
          exact .cons ⟨p,rfl⟩ ((ih ..).mp q)
    · intro h
      cases h with
      | cons w k =>
        rw [trace,w.1]
        simp only [(ih ..).mpr k,Except.map,Except.ok.injEq,List.cons.injEq]
        exact ⟨w.2.symm,trivial⟩

def inspect (z : Integrated.Report) (f : File) : Except Fault (List History) :=
  match duty z f.discharge with
  | none => .error Fault.noDuty
  | some d =>
    let js := sources z d
    if js=[] then .error .empty
    else if f.costs.map Pair.Cost.source=js then trace z f f.costs else .error (.need js)

theorem inspect_iff (z f hs) :
    inspect z f=.ok hs ↔ ∃ d, duty z f.discharge=some d ∧
      sources z d≠[] ∧ f.costs.map Pair.Cost.source=sources z d ∧ Attached z f f.costs hs := by
  cases h : duty z f.discharge with
  | none => simp [inspect,h]
  | some d =>
    by_cases e : sources z d=[] <;> by_cases j : f.costs.map Pair.Cost.source=sources z d <;>
      simp [inspect,h,j,e,read_iff]
end Dogma.Repeat.Common.Series
