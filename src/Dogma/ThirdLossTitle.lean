import Dogma.CreditSafeguard

set_option autoImplicit false





namespace Dogma.ThirdLoss
open Competition Replacement

inductive Voice where | motive | text
  deriving Repr, DecidableEq

def Voice.read : Voice → Replacement.Reading
  | .motive => .explanation
  | .text => .quotation

structure Origin where
  f : Facts
  meaning : Benefit.Meaning
  limits : Limits
  complete : Bool
  lien : Option Cession.Bundle.Satellite
  deriving Repr

def Origin.terms (o : Origin) : Attributes :=
  ⟨o.f.t.due, none, o.lien.map (·.term.key)⟩

def Origin.inventory (o : Origin) : Attach.Inventory :=
  ⟨o.f.bond, o.f.t.due, o.complete, o.lien.toList⟩

def initial (v : Voice) (o : Origin) : Option Portion := do
  let p ← Benefit.extract o.meaning v.read o.f o.limits o.terms
  if Cession.onMoney o.f.bond &&
     Attach.audit v.read o.f o.limits o.terms o.inventory == some p &&
     p.terms == o.terms && decide (0 < p.remaining ∧ 0 < p.acquired.units)
  then some p else none

def Initial (v : Voice) (o : Origin) (p : Portion) :=
  (∃ n, Benefit.linked o.meaning v.read o.f = some (.entitled n) ∧
    Follows o.limits o.f.bond n ∧ o.terms.due = o.f.t.due ∧
    separate o.f.bond o.terms = true ∧ Content o.f o.limits o.terms n p) ∧
  (o.f.bond.conduct = .doAct ∧ ∃ c, o.f.bond.object = .money c) ∧
  Attach.audit v.read o.f o.limits o.terms o.inventory = some p ∧
  p.terms = o.terms ∧ 0 < p.remaining ∧ 0 < p.acquired.units

theorem initial_iff (v o p) : initial v o = some p ↔ Initial v o p := by
  have money : Cession.onMoney o.f.bond = true ↔
      o.f.bond.conduct = .doAct ∧ ∃ c, o.f.bond.object = .money c := by
    cases h : o.f.bond.object <;> simp [Cession.onMoney,h]
  simp only [initial,bind,Option.bind_eq_some,Initial,← Benefit.authorized]
  constructor
  · rintro ⟨q,h,k⟩
    split at k
    · next ok =>
      cases k
      exact ⟨h,by simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,money,and_assoc] using ok⟩
    contradiction
  · rintro ⟨h,k⟩
    refine ⟨p,h,if_pos ?_⟩
    simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,money,and_assoc] using k

inductive Wing where | original | third
  deriving Repr, DecidableEq

structure Seats where
  holder : Person
  actor : Person
  live : Rights
  deriving Repr, DecidableEq

def start (p : Portion) : Seats :=
  ⟨p.predecessor,p.acquired.creditor,CreditSafeguard.rights p⟩

def Seats.owner (s : Seats) : Wing → Person
  | .original => s.holder
  | .third => s.actor

def Seats.units (s : Seats) : Wing → Nat
  | .original => s.live.original
  | .third => s.live.successor

def bond (o : Origin) (s : Seats) (w : Wing) : Bond :=
  {o.f.bond with creditor := s.owner w, units := s.units w}

def Seats.replace (s : Seats) (w : Wing) (who : Person) : Seats :=
  match w with
  | .original => {s with holder := who}
  | .third => {s with actor := who}

def Seats.reduce (s : Seats) (w : Wing) (n : Nat) : Seats :=
  {s with live := after s.live (match w with | .original => ⟨n,0⟩ | .third => ⟨0,n⟩)}

structure Deed where
  m : Cession.Move
  terms : Cession.Bargain
  permitted : Bool
  deriving Repr, DecidableEq

def Deed.event (d : Deed) : Cession.Event := ⟨d.m,.agreement d.terms,some d.m.date⟩



def papers (o : Origin) (s : Seats) (w : Wing) :=
  o.lien.toList.map fun a => {a with holder := s.owner w}

def position (o : Origin) (s : Seats) (w : Wing) : Cession.Right :=
  ⟨bond o s w,.ordinary,o.terms⟩

def passed (o : Origin) (s : Seats) (w : Wing) (d : Deed) :=
  Cession.Bundle.checked o.complete (position o s w) d.event d.m.date
    d.permitted .together (papers o s w)

def nextSeat (o : Origin) (s : Seats) (w : Wing) (d : Deed) :=
  position o (s.replace w d.m.next) w

def conveyed (o : Origin) (s : Seats) (w : Wing) (d : Deed) :=
  let t := s.replace w d.m.next
  d.terms.quantity == s.units w && t.holder != t.actor &&
    passed o s w d == some (nextSeat o s w d,papers o t w)

open Cession.Bundle in
def Conveyed (o : Origin) (s : Seats) (w : Wing) (d : Deed) :=
  let t := s.replace w d.m.next
  let r := position o s w
  let xs := papers o s w
  d.terms.quantity = s.units w ∧ t.holder ≠ t.actor ∧ o.complete = true ∧
  linkedRight r (xs.filter (present d.m)) = r ∧
  ∃ a, Cession.Change r d.event d.m.date d.permitted a ∧ a.prior.b.units = 0 ∧
    Many.Distinct (r.b.key :: xs.map (·.term.key)) ∧
    linkedRight a.acquired (attached .together d.m xs) = nextSeat o s w d ∧
    attached .together d.m xs = papers o t w

theorem conveyed_iff (o s w d) : conveyed o s w d = true ↔ Conveyed o s w d := by
  simp only [conveyed,Conveyed,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,passed,
    Cession.Bundle.checked_iff,Cession.Bundle.whole_iff,and_assoc]
  rfl

inductive Event where
  | cede (side : Wing) (deed : Deed)
  | receive (side : Wing) (cash : Item Delivery)
  deriving Repr, DecidableEq

def stamp {α : Type} (x : Item α) : Item Unit := ⟨x.uid,x.deal,x.time,()⟩

def Event.mark : Event → Item Unit
  | .cede _ d => ⟨d.m.id,d.m.deal,d.m.date,()⟩
  | .receive _ x => stamp x

def step (o : Origin) (s : Seats) : Event → Option Seats
  | .cede w d => if conveyed o s w d then some (s.replace w d.m.next) else none
  | .receive w x => if (bond o s w).direct x && decide (x.what.units ≤ s.units w)
    then some (s.reduce w x.what.units) else none

def Step (o : Origin) (s t : Seats) : Event → Prop
  | .cede w d => Conveyed o s w d ∧ t = s.replace w d.m.next
  | .receive w x => Qualifies (bond o s w) x ∧ x.what.units ≤ s.units w ∧
      t = s.reduce w x.what.units

theorem step_iff (o s e t) : step o s e = some t ↔ Step o s t e := by
  cases e with
  | cede w d =>
    by_cases h : Conveyed o s w d <;> simp [step,Step,conveyed_iff,h,eq_comm (a := t)]
  | receive w x =>
    by_cases h : Qualifies (bond o s w) x <;> by_cases k : x.what.units ≤ s.units w <;>
      simp [step,Step,direct_iff,h,k,eq_comm (a := t)]

def walk (o : Origin) (s : Seats) : List Event → Option Seats
  | [] => some s
  | e::es => (step o s e).bind fun t => walk o t es

inductive History (o : Origin) : Seats → List Event → Seats → Prop
  | nil (s) : History o s [] s
  | cons {s t u e es} : Step o s t e → History o t es u → History o s (e::es) u

theorem walk_iff (o s es u) : walk o s es = some u ↔ History o s es u := by
  induction es generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .nil _
    · intro h; cases h; rfl
  | cons e es ih =>
    rw [walk,Option.bind_eq_some]
    simp only [step_iff,ih]
    exact ⟨fun ⟨_,a,b⟩ => .cons a b,fun h => by cases h; exact ⟨_,by assumption,by assumption⟩⟩

def paidTo (w : Wing) : List Event → Nat
  | [] => 0
  | .cede _ _ :: es => paidTo w es
  | .receive v x :: es => (if w = v then x.what.units else 0) + paidTo w es

theorem conserved {o s es t} (h : History o s es t) (w : Wing) :
    paidTo w es + t.units w = s.units w := by
  induction h with
  | nil => simp [paidTo]
  | @cons a b c e xs movement _ ih =>
    cases e with
    | cede v d =>
      obtain ⟨_,rfl⟩ := movement
      cases v <;> cases w <;> exact ih
    | receive v x =>
      obtain ⟨_,le,rfl⟩ := movement
      cases v <;> cases w <;> simp [paidTo,Seats.units,Seats.reduce,after] at * <;> omega

end Dogma.ThirdLoss
