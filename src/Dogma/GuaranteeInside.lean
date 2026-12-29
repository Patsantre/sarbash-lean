import Dogma.GuaranteeChange



set_option autoImplicit false
namespace Dogma.Guarantee.Revision

inductive Delivery where | viaPrincipal | directly deriving Repr, DecidableEq
inductive Reach where | purpose | words deriving Repr, DecidableEq
structure Approval where
  principal : Person
  guarantee : Key
  proposal : Key
  received : Moment
  retro : Bool
  extra : Nat

def shield (v : Reach) (via : Delivery) :=
  v==Reach.purpose || via==Delivery.viaPrincipal

def counts (g : Undertaking) (proposalKey : Key) (appliesFrom cut known : Moment) (z : Approval) :=
  z.principal==g.parties.principal && z.guarantee==g.id && z.proposal==proposalKey &&
  appliesFrom.earlier z.received && z.received.through known && (z.retro || z.received.through cut)

theorem later (g id fromDate cut known z) :
    counts g id fromDate cut known z=true ↔
    z.principal=g.parties.principal ∧ z.guarantee=g.id ∧ z.proposal=id ∧
    fromDate.earlier z.received=true ∧ z.received.through known=true ∧
    (z.retro=true ∨ z.received.through cut=true) := by
  simp [counts,and_assoc]

structure Limit where
  primary : Nat
  extra : Nat
  proposal : Key
  start : Moment
structure Pair where
  outside : Nat
  inside : Option Nat
  deriving Repr, DecidableEq



def increases (g : Undertaking) (l : Limit) (cut known : Moment)
    (v : Reach) (via : Delivery) (a : Option Approval) :=
  if l.start.through cut then
    let outside := l.primary+l.extra
    let accepted := a.bind fun z => if counts g l.proposal l.start cut known z then
        some (min l.extra z.extra) else none
    Pair.mk outside (match accepted with
      | some k => some (l.primary+k)
      | none => if shield v via then some l.primary else none)
  else ⟨l.primary,some l.primary⟩

theorem effect (g l cut known v via) :
    let z := increases g l cut known v via none
    z.outside= l.primary+(if l.start.through cut then l.extra else 0) ∧
    (z.inside=none ↔ l.start.through cut=true ∧ v=.words ∧ via=.directly) ∧
    (∀ n, z.inside=some n → n=l.primary) := by
  cases v <;> cases via <;> cases t : l.start.through cut <;>
    simp [increases,t,shield] <;> intros <;> simp_all

theorem increase_iff (g l cut known v via a n) (higher : Limit.primary l < n) :
    (increases g l cut known v via a).inside=some n ↔
    l.start.through cut=true ∧ ∃ z, a=some z ∧
      counts g l.proposal l.start cut known z=true ∧ n=l.primary+min l.extra z.extra := by
  have ne : l.primary≠n := Nat.ne_of_lt higher
  cases a with
  | none =>
    cases t : l.start.through cut <;> cases u : shield v via <;> simp [increases,t,u,ne]
  | some z =>
    cases t : l.start.through cut <;> cases u : shield v via <;>
      cases r : counts g l.proposal l.start cut known z <;> simp [increases,t,u,r,ne] <;> omega

def amend : Limit := ⟨100,20,8,⟨14,2⟩⟩
def ok : Approval := ⟨2,5,8,⟨15,2⟩,false,10⟩
def look (c k : Moment) (a : Option Approval) := increases bank amend c k .purpose .directly a

theorem fact :
    look ⟨14,1⟩ ⟨15,2⟩ none = ⟨100,some 100⟩ ∧
    look ⟨14,2⟩ ⟨15,2⟩ none = ⟨120,some 100⟩ ∧
    increases bank amend ⟨15,2⟩ ⟨15,2⟩ .words .directly none=⟨120,none⟩ ∧
    increases bank amend ⟨15,2⟩ ⟨15,2⟩ .words .viaPrincipal none=⟨120,some 100⟩ ∧
    look ⟨15,2⟩ ⟨15,2⟩ (some ok)=⟨120,some 110⟩ ∧
    look ⟨15,2⟩ ⟨15,2⟩ (some {ok with proposal:=9})=⟨120,some 100⟩ ∧
    look ⟨15,2⟩ ⟨15,2⟩ (some {ok with extra:=40})=⟨120,some 120⟩ ∧
    look ⟨14,2⟩ ⟨15,2⟩ (some ok)=⟨120,some 100⟩ ∧
    look ⟨14,2⟩ ⟨15,2⟩ (some {ok with retro:=true})=⟨120,some 110⟩ ∧
    look ⟨14,2⟩ ⟨15,1⟩ (some {ok with retro:=true})=⟨120,some 100⟩ := by
  repeat' first | apply And.intro | rfl



def snapshot (g : Undertaking) (l : Limit) (cut known : Moment)
    (v : Reach) (via : Delivery) (a : Option Approval) :=
  if l.start.through known then increases g l cut known v via a else ⟨l.primary,some l.primary⟩

theorem observed (g l cut known v via a) :
    (snapshot g l cut known v via a).outside =
      l.primary+(if l.start.through cut && l.start.through known then l.extra else 0) := by
  cases u : l.start.through cut <;> cases w : l.start.through known <;>
    simp [snapshot,increases,u,w]

def priorAmount (cut known tick : Nat) (retro : Bool) : Option (List Nat) := do
  let z := snapshot bank400 ⟨400,200,8,⟨14,2⟩⟩ ⟨cut,2⟩ ⟨known,tick⟩ .purpose .viaPrincipal
    (some {ok with retro:=retro,extra:=200})
  let n ← z.inside
  return [z.outside,n,min z.outside 500 - min n 500]
def priorTime (via needs day pos : Nat) :=
  let cut : Moment := ⟨day,pos⟩
  let p := proposal via
  let a := {terms with approval:=needs==1}
  let start := if a.approval then letter.received else p.delivered
  let live := result p a [9] [letter] cut != Decision.granted
  let retained := live || !(counts bank400 8 start cut ⟨15,2⟩ ok)
  [live.toNat,retained.toNat,if live then 400 else 0]

theorem firstCut :
    priorAmount 14 14 1 false = some [400,400,0] ∧
    priorAmount 14 14 2 false = some [600,400,100] ∧
    priorAmount 14 15 1 true = some [600,400,100] ∧
    priorAmount 14 15 2 true = some [600,600,0] ∧
    priorAmount 15 14 1 true = some [400,400,0] := by
  repeat' first | apply And.intro | rfl



def start (a : Authority) (p : Proposal) (c : Consent) (v : Clock) :=
  if a.approval then effective v c else p.delivered
def growth (g : Undertaking) (f : Feed) (p : Proposal) (a : Authority)
    (events : List Key) (c : Consent) (v : Clock) :=
  let t := start a p c v
  match assessed g f p a events [c] t v,p.action with
  | some (n,.granted),.set m => if n < m then some (Limit.mk n (m-n) p.key t) else none
  | _,_ => none

theorem growth_iff (g f p a es c v l) : growth g f p a es c v=some l ↔
    ∃ n m, (Settlement.Calculates f p.delivered.day g.quantity n ∧
      decideChange {g with quantity:=.fixed n} p a n es [c] (start a p c v) v=.granted) ∧
      p.action=.set m ∧ n<m ∧ Limit.mk n (m-n) p.key (start a p c v)=l := by
  simp only [← assessed_iff,growth]
  cases h : assessed g f p a es [c] (start a p c v) v with
  | none => cases p.action <;> simp
  | some z =>
    rcases z with ⟨n,z⟩
    cases z <;> cases p.action <;> simp


def priorCut (g : Undertaking) (cut known : Moment) :=
  g.issued.through cut && cut.through known && decide (cut.day≤g.last)

def reached (p : Proposal) (a : Authority) (c : Consent) (v : Clock) (cut : Moment) :=
  p.delivered.through cut && (start a p c v).through cut

def pairAt (g : Undertaking) (f : Feed) (p : Proposal) (a : Authority)
    (events : List Key) (c : Consent) (v : Clock) (cut known : Moment)
    (u : Reach) (via : Delivery) (x : Option Approval) :=
  if priorCut g cut known then
    if reached p a c v cut then
      (growth g f p a events c v).map fun l => snapshot g l cut known u via x
    else
      (Settlement.resolve f cut.day g.quantity).map fun n => Pair.mk n (some n)
  else none

theorem connection :
    let p := {withdrawal with action:=.set 120}
    let r := {terms with powers:=[.amount]}
    let atTime := fun g c cut x =>
      pairAt g silent p r [9] c .receipt cut ⟨15,2⟩ .purpose .directly x
    atTime bank letter ⟨14,1⟩ none=some ⟨100,some 100⟩ ∧
    atTime bank letter ⟨14,2⟩ none=some ⟨120,some 100⟩ ∧
    atTime bank letter ⟨15,2⟩ (some ok)=some ⟨120,some 110⟩ ∧
    atTime bank letter ⟨15,2⟩ (some {ok with proposal:=9})=some ⟨120,some 100⟩ ∧
    atTime bank {letter with proposal:=9} ⟨15,2⟩ (some ok)=none ∧
    atTime bank400 letter ⟨15,2⟩ (some ok)=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Revision
