import Dogma.OffsetTriangle
set_option autoImplicit false

namespace Dogma.Offset.Triangle
open Cession

def start (f : File) (s : Share) : Bal :=
  ⟨s.acquired.b.units,f.counter.b.units,paid f.price,0⟩
def permit (v : Cut.Reading) (f : File) (s : Share) (n : Item Statement) (t : Moment) :=
  let time := timing v f (Cut.boundary f.mail f.price.event.move t) t
  let ordinary := Hearing.verdict {} (original f s n) t
  if !links f s n || n.what.received != some t then Evidence.no
  else if time=.conflict ∨ ordinary=.conflict then .conflict
  else if time=.no ∨ ordinary=.no then .no
  else if time=.unknown ∨ ordinary=.unknown then .unknown
  else .yes

theorem permit_iff (v : Cut.Reading) (f : File) (s : Share) (n : Item Statement) (t : Moment) :
    permit v f s n t=.yes ↔ Conditions v f s n t := by
  have light (a b : Evidence) (x y : Bool) :
      (if !x || y then Evidence.no
       else if a=.conflict ∨ b=.conflict then .conflict
       else if a=.no ∨ b=.no then .no
       else if a=.unknown ∨ b=.unknown then .unknown
       else .yes)=.yes ↔ (x && !y && a== .yes && b== .yes)=true := by
    cases a <;> cases b <;> cases x <;> cases y <;> decide
  rw [← conditions_iff]
  unfold permit conditions
  rw [light]; simp

theorem strictBefore (v f s n t u)
    (allowed : permit v f s n t=.yes)
    (past : Cut.boundary f.mail f.price.event.move t=.received u)
    (rule : v.view=.realBefore) (ordinary : f.mayPay=false) :
    f.price.initial.terms.due.earlier u=true := by
  have ok := ((permit_iff ..).mp allowed).2.2.1
  have opportunity := ((timing_iff ..).mp ok).2.2 u past rule
  simp [ordinary] at opportunity
  exact opportunity

def post (v : Cut.Reading) (f : File) (n : Item Statement) (t cut : Moment) : Option (Share × Bal) := do
  let s ← acquire f.price t
  if t.through cut && permit v f s n t== .yes then
    let z ← close (start f s) n.what.amount
    return (s,z)
  else none

def Net (v : Cut.Reading) (f : File) (n : Item Statement) (t cut : Moment) (s : Share) (z : Bal) :=
  Wire f.price ∧ Change (interim f.price) f.price.event t f.price.permitted s ∧
    t.through cut=true ∧ Conditions v f s n t ∧ Consumed (start f s) z n.what.amount
theorem post_iff (v : Cut.Reading) (f : File) (n : Item Statement) (t cut : Moment) (s : Share) (z : Bal) :
    post v f n t cut=some (s,z) ↔ Net v f n t cut s z := by
  simp only [post,bind,Option.bind_eq_some,Net]
  constructor
  · rintro ⟨x,g,k⟩
    split at k
    next e =>
      obtain ⟨y,p,eq⟩ := Option.bind_eq_some.mp k
      cases Option.some.inj eq
      obtain ⟨a,b⟩ := (acquire_iff ..).mp g
      simp [Bool.and_eq_true,permit_iff] at e
      exact ⟨a,b,e.1,e.2,(consume_iff ..).mp p⟩
    next => cases k
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨s,(acquire_iff ..).mpr ⟨a,b⟩,?_⟩
    simp [c,(permit_iff ..).mpr d,(consume_iff ..).mpr e]

theorem balance (v : Cut.Reading) (f : File) (n : Item Statement) (t cut : Moment) (s : Share) (z : Bal)
    (done : post v f n t cut=some (s,z)) :
    z.cash+s.prior.b.units+z.left+z.net=f.price.initial.b.units ∧
    z.counter+z.net=f.counter.b.units ∧ z.left+z.net=s.acquired.b.units ∧
    z.cash=paid f.price ∧ 0<z.net ∧ z.net ≤ n.what.amount ∧
    (z.net=n.what.amount ∨ z.left=0 ∨ z.counter=0) := by
  obtain ⟨a,b,_,_,q,h⟩ := (post_iff ..).mp done
  have k := (conservation _ _ _ ((acquire_iff ..).mpr ⟨a,b⟩)).1
  simp only [start] at h
  omega

def proposed (f : File) (t : Moment) (id q : Nat) : Item Statement :=
  let m := f.price.event.move
  ⟨id,m.deal,t,⟨m.debtor,m.next,f.counter.b.key,m.key,q,some t⟩⟩
def possible (v : Cut.Reading) (f : File) (t : Moment) :=
  let n := proposed f t 0 f.counter.b.units
  (post v f n t t).isSome

theorem possible_iff (v : Cut.Reading) (f : File) (t : Moment) :
    possible v f t=true ↔ ∃ s z, Net v f (proposed f t 0 f.counter.b.units) t t s z := by
  simp only [possible,← post_iff]
  cases post v f (proposed f t 0 f.counter.b.units) t t with
  | none => simp
  | some p => cases p; simp

inductive Liability where | general | accepted
  deriving Repr, DecidableEq
def risk (v : Liability) (f : File) (openRight : Bool) (assumed : List Key) (allowed : Bool) :=
  openRight && (v== .general || !Warranty.shift assumed allowed (.objection f.counter.b.key))

theorem risk_iff (v : Liability) (f : File) (openRight : Bool) (xs : List Key) (ok : Bool) :
    risk v f openRight xs ok=true ↔
      openRight=true ∧ (v=.general ∨ ¬(ok=true ∧ f.counter.b.key ∈ xs)) := by
  cases ok <;> simp [risk,Warranty.shift,Bool.and_eq_true,Bool.or_eq_true]

end Dogma.Offset.Triangle
