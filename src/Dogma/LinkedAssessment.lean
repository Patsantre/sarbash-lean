import Dogma.LinkedDateTests
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked



def callsAt (f : Contract) (t : Moment) := f.x.calls.filter fun k => k.time.through t
def snapshot (f : Contract) (t : Moment) :=
  {atPoint f.x t with calls:=callsAt f t}

def admissibleAt (f : Contract) (e : Quality.Event) (a : Timing.Fixed.Reply) :=
  let t := e.act.time
  permitted f t && (f.x.principal.direct e.act && e.received==(a==.received)) && Trace.ordered (callsAt f t) &&
    (tape f t).all (fun p => p.uid != e.act.uid && p.time != t) &&
    (callsAt f t).all fun k => k.uid != e.act.uid &&
      k.what.received.all k.time.through && (tape f t).all fun p => p.uid != k.uid

structure Findings where
  period : Option Timing.Window
  offer : Option (Bool × Bool)
  available : Bool
  losses : Bool
  deriving Repr, DecidableEq




def accepted (f : Contract) (e : Quality.Event) :=
  tape f e.act.time ++ (if e.received then [e.act] else [])
def remains (f : Contract) (e : Quality.Event) :=
  f.x.principal.units-volume f.x.principal e.act.time (accepted f e)

def canAct (f : Contract) (e : Quality.Event) (v : Reading) (u : Basis)
    (r : Defence) (w : Way) (n : Nat) :=
  choose r v u (snapshot f e.act.time) w n && decide (n≤remains f e)



def assess (f : Contract) (e : Quality.Event) (sites : List Standard.Rule)
    (a : Timing.Fixed.Reply) (v : Reading) (u : Basis) (r : Defence)
    (w : Way) (n : Nat) (h : Consequence) :=
  let t := e.act.time
  let x := snapshot f t
  if admissibleAt f e a then
    some (Findings.mk ((scheduled f t).bind id) (response f e sites a)
      (canAct f e v u r w n) (damages u x h))
  else none

theorem oneView (f e sites a v u r w n h z) : assess f e sites a v u r w n h=some z ↔
    admissibleAt f e a=true ∧ scheduled f e.act.time=some z.period ∧
    response f e sites a=z.offer ∧
    canAct f e v u r w n=z.available ∧
    damages u (snapshot f e.act.time) h=z.losses := by
  cases q : admissibleAt f e a
  · simp [assess,q]
  · have p := q
    simp only [admissibleAt,Bool.and_eq_true] at p
    have k := p.1.1.1.1
    cases z
    simp [assess,q,scheduled,k]

theorem observed (f e sites a v u r w n h z)
    (ok : assess f e sites a v u r w n h=some z) :
    f.complete=true ∧ e.act.time.through f.x.advance.cut=true ∧
    Trace.Admissible (snapshot f e.act.time).advance.paid ∧
    (∀ p∈(snapshot f e.act.time).advance.paid,
      p∈f.x.advance.paid ∧ p.time.through e.act.time=true) ∧
    (∀ k∈(snapshot f e.act.time).calls,k∈f.x.calls ∧ k.time.through e.act.time=true) ∧
    (z.offer=some (false,true) → a=.refused) := by
  obtain ⟨q,_,s,_,_⟩ := (oneView ..).mp ok
  simp only [admissibleAt,Bool.and_eq_true] at q
  obtain ⟨p,m,_,_,_,_,_,_,_,_,_,_,_,d⟩ := (admissible ..).mp q.1.1.1.1
  exact ⟨p,m,d,fun _ g => List.mem_filter.mp g,fun _ g => List.mem_filter.mp g,
    fun k => ((delayCreditor ..).mp (s.trans k)).1⟩

namespace Tests
def given (amount : Nat) :=
  withTape (buy amount) [remit 33 3 1 1,remit 12 4 1 2,remit 55 8 2 3,remit 1 8 4 2]

def showAt (f : Contract) (t : Moment) (a : Timing.Fixed.Reply) (n : Nat) :=
  let e := item t.day
  assess f {e with act:={e.act with time:=t}} DefaultTime.base.places a
    .with328 .explanation .cooperation .decline n harm

theorem repeated :
    showAt (given 45) ⟨6,3⟩ .waiting 55=
      some ⟨some ⟨5,9⟩,some (false,false),true,true⟩ ∧
    showAt (given 45) ⟨6,3⟩ .refused 55=
      some ⟨some ⟨5,9⟩,some (false,true),true,true⟩ ∧
    showAt (given 45) ⟨6,3⟩ .refused 56=
      some ⟨some ⟨5,9⟩,some (false,true),false,true⟩ ∧
    showAt (given 46) ⟨6,3⟩ .refused 55=some ⟨none,none,true,true⟩ ∧
    showAt (given 46) ⟨8,3⟩ .waiting 55=some ⟨some ⟨9,13⟩,none,false,true⟩ ∧
    showAt (given 46) ⟨8,4⟩ .waiting 55=none ∧
    showAt {given 45 with complete:=false} ⟨6,3⟩ .refused 55=none ∧
    showAt (given 45) ⟨6,3⟩ .received 55=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.ExchangeTime.Linked
