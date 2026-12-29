import Dogma.ImmediateMessage
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated



def apart : List Message → Bool
  | [] => true
  | a::xs => (xs.all fun b => a.sent.time != b.sent.time) && apart xs

def recorded (t : Moment) (m : Message) :=
  visible t m || (arrival t m).isSome

def known (t : Moment) (xs : List Message) := xs.filter (recorded t)
def grades (v : Trigger) (t : Moment) (xs : List Message) :=
  (known t xs).map fun m => timely t m v

theorem graded (v t xs e) :
    e ∈ grades v t xs ↔ ∃ m ∈ xs, recorded t m=true ∧ timely t m v=e := by
  simp only [grades,known,List.mem_map,List.mem_filter,and_assoc]

structure Packet where
  asOf : Moment
  sent : Scope
  delivered : Scope
  mail : List Message
  deriving DecidableEq, Repr

def Packet.scope (s : Packet) : Trigger → Scope
  | .dispatch => s.sent
  | .delivery => s.delivered

def Packet.outcome (s : Packet) (v : Trigger) :=
  decideAt (s.scope v) (grades v s.asOf s.mail)

theorem fulfilled (s : Packet) (v) :
    s.outcome v=.performed ↔
     ∃ m ∈ s.mail, recorded s.asOf m=true ∧ ∃ x, act s.asOf m v=some x ∧ x.prompt=.yes := by
  simp only [Packet.outcome,performed_iff,graded,found]

theorem failure (s : Packet) (v) :
    s.outcome v=.missed ↔
    (s.scope v).expired=.yes ∧ (s.scope v).exhaustive=.yes ∧
    ∀ m ∈ s.mail, recorded s.asOf m=true → timely s.asOf m v=.no := by
  rw [Packet.outcome,missed_iff]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · exact fun all m h x => all _ ((graded ..).mpr ⟨m,h,x,rfl⟩)
  intro all e inside
  obtain ⟨m,g,x,rfl⟩ := (graded ..).mp inside
  exact all _ g x

def acceptable (i : Integrated.Request) (n : EventId) (d : Duty) (s : Packet) :=
  let t := s.asOf
  let m := known t s.mail
  d.paid.id==n && (atEvent d.paid).through t &&
  decide (t.day≤i.input.story.raw.asOf) && (i.input.story.raw.events.all fun x => (atEvent x).through t) &&
  apart m && m.all (fun x => visible t x && concerns d t x)

def Relevant (i : Integrated.Request) (n : EventId) (d : Duty) (s : Packet) :=
  d.paid.id=n ∧ (atEvent d.paid).through s.asOf=true ∧ s.asOf.day≤i.input.story.raw.asOf ∧
  (∀ x ∈ i.input.story.raw.events, (atEvent x).through s.asOf=true) ∧
  apart (known s.asOf s.mail)=true ∧
  ∀ m ∈ s.mail, recorded s.asOf m=true → visible s.asOf m=true ∧ Related d s.asOf m

theorem relevant_iff (i n d s) : acceptable i n d s=true ↔ Relevant i n d s := by
  simp only [acceptable,Relevant,known,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,concerns_iff,List.mem_filter,and_assoc, and_imp]

structure Answer where
  duty : Duty
  sent : Finding
  received : Finding
  deriving DecidableEq, Repr

def answer (d : Duty) (s : Packet) : Answer :=
  ⟨d,s.outcome .dispatch,s.outcome .delivery⟩

def inspect (i : Integrated.Request) (n : EventId) (s : Packet) : Option Answer := do
  let z ← (Integrated.evaluate i strict).toOption
  let d ← Repeat.duty z n
  if acceptable i n d s then some (answer d s) else none

theorem checked (i n s x) :
    inspect i n s=some x ↔
    ∃ z d, Integrated.Recorded i z ∧ z.passes strict=true ∧ Required z n d ∧
      Relevant i n d s ∧ x=answer d s := by
  constructor
  · intro h
    cases e : Integrated.evaluate i strict with
    | error => simp [inspect,e,Except.toOption,bind,Option.bind] at h
    | ok z =>
      cases u : Repeat.duty z n with
      | none => simp [inspect,e,Except.toOption,bind,Option.bind,u] at h
      | some d =>
        simp [inspect,e,Except.toOption,bind,Option.bind,u] at h
        exact ⟨z,d,(Integrated.graph.mp e).1,(Integrated.graph.mp e).2,
          (duty_iff ..).mp u,(relevant_iff ..).mp h.1,h.2.symm⟩
  rintro ⟨z,d,b,c,l,a,rfl⟩
  have h : Integrated.evaluate i strict=.ok z := Integrated.graph.mpr ⟨b,c⟩
  simp [inspect,h,Except.toOption,bind,Option.bind,(duty_iff ..).mpr l,(relevant_iff ..).mpr a]

end Dogma.Repeat.Immediate
