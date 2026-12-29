import Dogma.EdictRisk
set_option autoImplicit false
namespace Dogma.Edict.Revival

inductive Cause where | repeal | invalidity
  deriving Repr, DecidableEq

structure Removal where
  order : Key
  result : Cause
  since : Moment
  regular : Bool
  deriving Repr, DecidableEq

def lifted (g : Order) (z : Removal) (t : Moment) :=
  g.id==z.order && g.starts.earlier z.since && z.since.through t && z.regular

theorem lifting (g z t) :
    lifted g z t=true ↔ g.id=z.order ∧ g.starts.earlier z.since=true ∧
    z.since.through t=true ∧ z.regular=true := by simp [lifted,and_assoc]

theorem alike (g z t c) : lifted g {z with result:=c} t=lifted g z t := rfl

inductive Anchor where | start | news | removal | learned
  deriving Repr, DecidableEq
inductive Review where | atCut | retrospective
  deriving Repr, DecidableEq

structure Rule where
  startFrom : Anchor
  days : Nat
  allowEarlier : Bool
  asOf : Review
  deriving Repr, DecidableEq

structure History where
  g : Order
  liftedBy : Removal
  told : Moment
  notified : Moment
  deriving Repr, DecidableEq

def first (a : History) : Anchor → Moment
  | .start => a.g.starts
  | .news => a.told
  | .removal => a.liftedBy.since
  | .learned => a.notified
def deadline (t : Moment) (n : Nat) : Moment := ⟨t.day+n,t.pos⟩

def within (r : Rule) (a : History) (t : Moment) :=
  let u := first a r.startFrom
  a.g.starts.through t && (u.through t || r.allowEarlier) && t.through (deadline u r.days)

theorem window (r a t) :
    within r a t=true ↔ a.g.starts.through t=true ∧
      ((first a r.startFrom).through t=true ∨ r.allowEarlier=true) ∧
      t.through (deadline (first a r.startFrom) r.days)=true := by
  simp [within,and_assoc]

structure Refusal where
  addressedAct : Key
  debt : Key
  deal : Deal
  sentBy : Person
  to : Person
  sent : Moment
  received : Moment
  known : Moment
  effective : Bool
  deriving Repr, DecidableEq

def coherent (a : History) :=
  a.g.starts.through a.told && a.liftedBy.since.through a.notified

def accepted (r : Rule) (a : History) (cut seen : Moment) (e : Refusal) :=
  let b := a.g.target
  coherent a && cut.through seen && a.g.id==e.addressedAct && b.key==e.debt &&
    b.deal==e.deal && b.creditor==e.sentBy && b.debtor==e.to &&
    a.g.starts.through e.sent && e.sent.through e.received && e.received.through e.known &&
    e.known.through seen && e.effective && within r a e.received &&
    (r.asOf== .retrospective || e.received.through cut)

def Valid (r : Rule) (a : History) (cut seen : Moment) (e : Refusal) :=
  let b := a.g.target
  a.g.starts.through a.told=true ∧ a.liftedBy.since.through a.notified=true ∧
    cut.through seen=true ∧ a.g.id=e.addressedAct ∧ b.key=e.debt ∧
    b.deal=e.deal ∧ b.creditor=e.sentBy ∧ b.debtor=e.to ∧
    a.g.starts.through e.sent=true ∧ e.sent.through e.received=true ∧
    e.received.through e.known=true ∧ e.known.through seen=true ∧
    e.effective=true ∧ within r a e.received=true ∧
    (r.asOf=.retrospective ∨ e.received.through cut=true)

theorem qualified (r a c s e) : accepted r a c s e=true ↔ Valid r a c s e := by
  simp [Valid,accepted,coherent,and_assoc]

theorem after (r : Rule) (a c s e) (x : c.earlier e.received=true) :
    accepted {r with asOf:=.atCut} a c s e=false := by
  have t : e.received.through c=false := by
    rw [←Bool.not_eq_true];simp only [Moment.before_iff,Moment.through_iff] at x ⊢;omega
  rw [←Bool.not_eq_true,qualified];simp [Valid,t]

inductive Logic where | each | literal
  deriving Repr, DecidableEq

def allow (v : Logic) (excepted refused : Bool) :=
  match v with
  | .each => !excepted && !refused
  | .literal => !excepted || !refused

theorem divergence (x y) : allow .each x y≠allow .literal x y ↔ x≠y := by
  cases x <;> cases y <;> decide

theorem t23 (x y) (h : x≠y) : ¬∃ b,allow .each x y=b ∧ allow .literal x y=b := by
  rintro ⟨b,m,n⟩;exact (divergence x y).mpr h (m.trans n.symm)

inductive Term where | original | bar | later (t : Moment)
  deriving Repr, DecidableEq

def exclude (a : Term) (nature : Bool) := a== .bar || nature

def verdict (v : Logic) (b c : Bool) :=
  if allow v b c then Status.restored else if b then .excepted else .refused

def follow (v : Logic) (s : Status) (removed other refused : Bool) :=
  match s with
  | .ceased => if removed then verdict v other refused else .ceased
  | .retained => if removed then Status.remains else .retained
  | _ => s

theorem resume (v b c) :
    verdict v b c=.restored ↔
      (v=.each ∧ b=false ∧ c=false) ∨ (v=.literal ∧ (b=false ∨ c=false)) := by
  cases v <;> cases b <;> cases c <;> decide

theorem sameDebt (v b c) :
    follow v .retained true b c=.remains ∧ follow v .retained false b c=.retained := by
  exact ⟨rfl,rfl⟩

theorem dispute (s z x y) :
    follow .each s z x y≠follow .literal s z x y ↔ s=.ceased ∧ z=true ∧ x≠y := by
  cases s <;> cases z <;> cases x <;> cases y <;> decide
end Dogma.Edict.Revival
