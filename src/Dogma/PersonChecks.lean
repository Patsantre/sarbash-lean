import Dogma.Defects
import Dogma.Redistribution
import Dogma.TransferExtent
set_option autoImplicit false

namespace Dogma.Replacement

theorem qualified (v : Reading) (f : Facts) (l : Limits) (x : Attributes) (p : Portion)
    (h : issue v f l x=some p) :
    f.t.elsewhereDefective=false ∧
      ∀ d, f.own=some d → Actor.Commissioned f.t.frame → Actor.Triangle f.t.frame d.against := by
  obtain ⟨n,g,_⟩ := (issue_iff ..).mp h
  have proper := ((primary v f n).mp g).1
  refine ⟨proper.2.2.2.1,fun d k m => ?_⟩
  exact ((proper.1 d k).1).resolve_left (fun z => z m)

def changed (k d : Nat) :=
  {commissioned with own:=some ⟨{Actor.buyer with key:=k,deal:=d},100,8⟩}
def defective := {initiativePayment 40 with t:={(initiativePayment 40).t with elsewhereDefective:=true}}

theorem exactDebt :
    internalBalance (changed 9 18)=some (0,0) ∧
    internalBalance (changed 10 18)=none ∧ internalBalance (changed 9 99)=none ∧
    (changed 10 18).paid=100 ∧ defective.paid=40 ∧
    solution .quotation defective=.unreconciled ∧
    solution .explanation defective=.unreconciled ∧
    solution .explanation (initiativePayment 40)=.entitled 40 := by decide

end Dogma.Replacement

namespace Dogma.Quality



def period (v : Standard.Reading) (o : Order) (e : Event) (first : Moment) :=
  first.through e.act.time && (inspect v o e).finished

theorem inside (v : Standard.Reading) (o : Order) (e : Event) (first : Moment) :
    period v o e first=true ↔
      (first.day<e.act.time.day ∨ first.day=e.act.time.day ∧ first.pos≤e.act.time.pos) ∧
      Exact v o e ∧ e.received=true := by
  simp only [period,Bool.and_eq_true,Moment.through_iff,complete_iff]

theorem edges :
    period .alternative goods (truck 0 true) ⟨5,1⟩=false ∧
    period .alternative goods (truck 1 true) ⟨5,1⟩=true ∧
    period .alternative goods (truck 2 true) ⟨5,1⟩=true ∧
    period .alternative goods (truck 3 true) ⟨5,1⟩=false := by decide

end Dogma.Quality

namespace Dogma.Rank



def completion (s : State) := if s.toForward≤s.seniorOpen then some (s.seniorOpen-s.toForward) else none

theorem completion_iff (s : State) (n : Nat) :
    completion s=some n ↔ s.toForward+n=s.seniorOpen := by
  unfold completion; split <;> simp <;> omega

def jointly (c : Pact) (x : Item Delivery) (ys : List (Item Delivery)) (t : Moment) :=
  (distribute c x ys t).bind fun s => (completion s).map fun n => (s,n)

theorem jointly_iff (c : Pact) (x : Item Delivery) (ys : List (Item Delivery))
    (t : Moment) (s : State) (n : Nat) :
    jointly c x ys t=some (s,n) ↔
      Law c x ys t s ∧ (duty c x).units+n=c.senior.units := by
  have a (s : State) (h : Law c x ys t s) :
      (s.toForward+n=s.seniorOpen ↔ (duty c x).units+n=c.senior.units) := by
    obtain ⟨_,_,_,m,_,v⟩ := h
    unfold Balanced at v
    simp only [duty]
    omega
  constructor
  · intro h
    obtain ⟨p,v,w⟩ := Option.bind_eq_some.mp h
    cases k : completion p with
    | none => simp [k] at w
    | some b =>
      simp [k] at w
      obtain ⟨rfl,rfl⟩ := w
      have law := (distribute_iff ..).mp v
      exact ⟨law,(a _ law).mp ((completion_iff ..).mp k)⟩
  · rintro ⟨law,w⟩
    simp [jointly,(distribute_iff ..).mpr law,(completion_iff ..).mpr ((a _ law).mpr w)]

def short (n : Nat) := {pact with senior:={pact.senior with units:=n}}

theorem gapOne :
    distribute (short 29) received [send 2 2 29] ⟨5,3⟩=some ⟨10,1,0,29⟩ ∧
    jointly (short 29) received [send 2 2 29] ⟨5,3⟩=none ∧
    jointly (short 30) received [send 2 2 29] ⟨5,3⟩=some (⟨10,1,1,29⟩,0) ∧
    simultaneous 29 30 0 29 0=none ∧ simultaneous 30 30 0 29 0=some (1,1) := by decide

end Dogma.Rank
