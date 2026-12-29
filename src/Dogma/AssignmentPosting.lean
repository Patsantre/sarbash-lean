import Dogma.AssignmentControls
import Dogma.CessionConsent
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000
namespace Dogma.Offset.Triangle.ByAssignment.Current
open Cession
namespace Verified

inductive Outcome where
  | collision | early | prohibited | denied | unknown | conflict | zero
  | posted (part : Share) (after : Bal)
  deriving Repr, DecidableEq

def closeAs (s : Share) (e : Evidence) (b : Option Bal) : Outcome :=
  match e with
  | .no => .denied
  | .unknown => .unknown
  | .conflict => .conflict
  | .yes => match b with
    | none => .zero
    | some z => .posted s z

def report (v : Policy) (r : Controls) (f : File) (n : Item Statement) (t cut : Moment) :=
  (assess v (scope r f) f t cut).map fun s =>
    if !(separate f && fresh f n) then .collision
    else if !(onTime r f n && available v f n) then .early
    else if !within r n then .prohibited
    else closeAs s (permit v.law f s n t) (close (start f s) n.what.amount)

theorem closeAs_iff (s e b x z) :
    closeAs s e b=.posted x z ↔ s=x ∧ e=.yes ∧ b=some z := by
  cases e <;> cases b <;> simp [closeAs]

theorem posted_iff (v r f n t cut s z) :
    report v r f n t cut=.ok (.posted s z) ↔
    separate f=true ∧ fresh f n=true ∧ onTime r f n=true ∧ Within r n ∧
    book v (scope r f) f n t cut=.ok (some (s,z)) := by
  rw [←within_iff,book_iff,Record,← assess_iff,←permit_iff,←consume_iff]
  cases g : assess v (scope r f) f t cut with
  | error e => simp [report,g,Except.map]
  | ok x =>
    simp only [report,g,Except.map,Except.ok.injEq]
    have a : available v f n=true ↔ (v.clock=.received ∨ f.arose.through n.time=true) := by
      simp [available]
    rw [←a]
    cases separate f <;> cases fresh f n <;>
      cases onTime r f n <;> cases available v f n <;> cases within r n <;>
      simp [closeAs_iff]
    rintro rfl
    rfl

theorem possible_iff (v r f t cut) :
    (∃ n s z, report v r f n t cut = .ok (.posted s z)) ↔
    separate f=true ∧ Within r (proposed f t (unused f) 1) ∧ ask v (scope r f) f t cut = .ok .yes := by
  rw [possible]
  constructor
  · rintro ⟨n,s,z,h⟩
    obtain ⟨a,_,_,w,k⟩ := (posted_iff ..).mp h
    have l := ((book_iff ..).mp k).2.2.1.1
    obtain ⟨_,_,_,_,p,u,_⟩ := account k
    exact ⟨a,lesser _ _ _ _ t (unused f) l (by omega) w,n,s,z,k⟩
  rintro ⟨a,m,n,s,z,k⟩
  obtain ⟨y,hy⟩ := reissue k (unused f) 1 (by decide)
  have d := ((book_iff ..).mp hy).2.2.1
  exact ⟨_,s,y,(posted_iff ..).mpr ⟨a,spare ..,(timely_iff ..).mpr
    (fun _ => ⟨(born d).1,mature d⟩),m,hy⟩⟩

theorem preserving {v r f n t cut s z}
    (ok : report v r f n t cut=.ok (.posted s z)) :
    Homogeneous f s ∧ s.acquired.b.object=f.price.initial.b.object ∧
    z.cash+s.prior.b.units+z.left+z.net=f.price.initial.b.units ∧
    z.counter+z.net=f.counter.b.units ∧ 0<z.net ∧ z.net≤n.what.amount := by
  have k := ((posted_iff ..).mp ok).2.2.2.2
  obtain ⟨a,b,_,_,g,u,_⟩ := account k
  exact ⟨(kind k).1,(kind k).2,a,b,g,u⟩

theorem disjointExpense {v r f n t cut s z why paid}
    (ok : report v r f n t cut=.ok (.posted s z))
    (given : f.price.event.cause=.expense why paid) :
    paid.delivery.uid ≠ f.price.event.move.id ∧ paid.delivery.uid ≠ n.uid ∧
      ∀ w, f.price.wire=some w → paid.delivery.uid ≠ w.uid := by
  obtain ⟨a,b,_⟩ := (posted_iff ..).mp ok
  have p := (separate_iff ..).mp a
  have q := (fresh_iff ..).mp b
  simp only [paidKey,given,ne_eq,Option.some.injEq] at p q
  exact ⟨p.1,q.2.1,fun w h => (p.2 w h).2⟩

end Verified



structure Accepted where
  move : Move
  transferred : Bond
  opposite : Bond
  deriving Repr, DecidableEq

def normalize (a : Accepted) : Accepted :=
  ⟨a.move,{a.transferred with units:=0},{a.opposite with units:=0}⟩

theorem stableAmount (a : Accepted) (i j) :
    normalize {a with transferred:={a.transferred with units:=i},opposite:={a.opposite with units:=j}}=
      normalize a := rfl

def named (f : File) : Accepted :=
  ⟨f.price.event.move,{f.price.initial.b with units:=0},{f.counter.b with units:=0}⟩

def acceptedKeys (f : File) (xs : List Accepted) :=
  if named f ∈ xs.map normalize then [f.counter.b.key] else []

theorem accepted_iff (f xs) :
    f.counter.b.key ∈ acceptedKeys f xs ↔ named f ∈ xs.map normalize := by
  by_cases h : named f ∈ xs.map normalize <;> simp [acceptedKeys,h]

theorem knownAmounts (f : File) (xs : List Accepted) :
    f.counter.b.key ∈ acceptedKeys f xs ↔ ∃ a ∈ xs, normalize a=named f := by
  rw [accepted_iff,List.mem_map]

theorem specified (f g) (h : named f=named g) :
    f.price.event.move=g.price.event.move ∧
    f.price.initial.b.deal=g.price.initial.b.deal ∧
    f.counter.b.deal=g.counter.b.deal ∧ f.counter.b.key=g.counter.b.key ∧
    f.counter.b.object=g.counter.b.object ∧ f.counter.b.creditor=g.counter.b.creditor ∧
    f.counter.b.debtor=g.counter.b.debtor := by
  obtain ⟨m,r,a⟩ := Accepted.mk.inj h
  have d := congrArg Bond.deal r
  have k := congrArg Bond.deal a
  have l := congrArg Bond.key a
  have o := congrArg Bond.object a
  have c := congrArg Bond.creditor a
  have u := congrArg Bond.debtor a
  exact ⟨m,d,k,l,o,c,u⟩



def exposure (v : Policy) (c : Verified.Controls) (f : File) (t cut : Moment)
    (r : Liability) (xs : List Accepted) (ok : Bool) : Except Refusal Evidence :=
  if !Verified.separate f then .error .inconsistent else
    (ask {v with scope:=.contract} (Verified.scope c f) f t cut).map fun e =>
      under e (Verified.within c (proposed f t (Verified.unused f) 1) && risk r f true (acceptedKeys f xs) ok)

theorem refined (v c f t cut r xs ok e b)
    (valid : Verified.separate f=true)
    (a : ask {v with scope:=.contract} (Verified.scope c f) f t cut=.ok e) :
    (∃ u, exposure v c f t cut r xs ok=.ok u ∧ u.allows b=true) ↔
    ∃ x, e.allows x=true ∧ (x && (Verified.within c (proposed f t (Verified.unused f) 1)
      && risk r f true (acceptedKeys f xs) ok))=b := by
  simp [exposure,valid,a,Except.map,under_iff]

theorem takenOver (v c f t cut xs e) (valid : Verified.separate f=true)
    (a : ask {v with scope:=.contract} (Verified.scope c f) f t cut=.ok e)
    (known : e≠.conflict) (fixed : named f ∈ xs.map normalize) :
    exposure v c f t cut .accepted xs true = .ok .no := by
  simp [exposure,valid,a,Except.map,risk,Warranty.shift,acceptedKeys,fixed,under,known]

theorem riskAt (v c f t cut r xs ok) :
    exposure v c f t cut r xs ok = .ok .yes ↔
      (∃ n s z, Verified.report {v with scope:=.contract} c f n t cut = .ok (.posted s z)) ∧
      (r=.general ∨ ¬(ok=true ∧ named f ∈ xs.map normalize)) := by
  rw [Verified.possible_iff,← Verified.within_iff]
  have k := risk_iff r f true (acceptedKeys f xs) ok
  simp only [true_and,accepted_iff] at k
  rw [←k]
  cases j : Verified.separate f
  · simp [exposure,j]
  cases h : ask {v with scope:=.contract} (Verified.scope c f) f t cut with
  | error err => simp [exposure,h,Except.map,j]
  | ok e =>
    cases w : Verified.within c (proposed f t (Verified.unused f) 1) <;>
      cases e <;> cases l : risk r f true (acceptedKeys f xs) ok <;>
      simp [exposure,h,Except.map,l,under,j,w]

theorem outside (v c f t cut r xs ok)
    (h : ¬∃ a, f.price.event.cause = .agreement a) :
    exposure v c f t cut r xs ok ≠ .ok .yes := by
  intro x
  obtain ⟨⟨n,s,z,g⟩,_⟩ := (riskAt ..).mp x
  have b := ((Verified.posted_iff ..).mp g).2.2.2.2
  exact h (((book_iff ..).mp b).1.2.2.1.resolve_right (by intro h0; cases h0))

end Dogma.Offset.Triangle.ByAssignment.Current
