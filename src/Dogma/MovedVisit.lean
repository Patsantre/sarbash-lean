import Dogma.PhysicalVisit
import Dogma.Relocation




set_option autoImplicit false
namespace Dogma.Venue.Journey
open Attend (Visit appears toDebtor usual)

inductive Purpose where | deliver | collectEmpty
  deriving Repr, DecidableEq

structure Trip where
  purpose : Purpose
  left : Moment
  aware : Option Bool
  arrived : Item Visit
  deriving Repr, DecidableEq

def arrival (m : Move) (t : Moment) (e : Extra) (x : Trip) :=
  changed .quote m t && pair m.before.claim m.movedBy e.paidBy &&
    m.date.through x.left && x.left.earlier x.arrived.time &&
    appears m.before t ⟨m.before.claim,e.paidBy,m.movedBy,x.arrived.what.site⟩ x.arrived

def Arrival (m : Move) (t : Moment) (e : Extra) (x : Trip) :=
  Moved .quote m t ∧ Parties m.before.claim m.movedBy e.paidBy ∧
    m.date.through x.left=true ∧ x.left.earlier x.arrived.time=true ∧
    x.arrived.deal=m.before.claim.deal ∧ x.arrived.what.debt=m.before.claim ∧
    x.arrived.what.who=e.paidBy ∧ x.arrived.what.whom=m.movedBy ∧
    m.before.born.through x.arrived.time=true ∧ x.arrived.time.through t=true

theorem arrival_iff (m t e x) : arrival m t e x=true ↔ Arrival m t e x := by
  cases x with | mk u d k a =>
    cases a with | mk n b v p =>
      cases p
      simp [arrival,Arrival,appears,changed_iff,pair_iff,and_assoc]

def destination (m : Move) (x : Trip) :=
  match x.aware with
  | none => false
  | some true => x.arrived.what.site==m.newSite
  | some false => !(m.notified.any (fun (u : Moment) => u.through x.left)) &&
      x.arrived.what.site==m.oldSite

def Target (m : Move) (x : Trip) :=
  (x.aware=some true ∧ x.arrived.what.site=m.newSite) ∨
    (x.aware=some false ∧ (∀ u,m.notified=some u → u.through x.left=false) ∧
      x.arrived.what.site=m.oldSite)

theorem target_iff (m x) : destination m x=true ↔ Target m x := by
  cases h : x.aware with
  | none => simp [destination,Target,h]
  | some b => cases b <;> cases k : m.notified <;> simp [destination,Target,h,k,Option.any]




def pickup : Category → Bool
  | .goods (.short _ _ true) => true
  | _ => false

def agreedRoute (m : Move) :=
  pickup m.before.category && pickup m.following.category &&
    m.before.pointers.written.contract==some m.oldSite &&
    m.following.pointers.written.contract==some m.newSite

def fallbackRoute (m : Move) (x : Trip) :=
  usual m.before true==some (toDebtor m.before) &&
  usual m.following true==some x.arrived.what &&
  m.before.category==Category.goods (.short false [] true) &&
  m.following.category==m.before.category

theorem agreedRoute_iff (m) : agreedRoute m=true ↔
    (∃ b xs,m.before.category=.goods (.short b xs true)) ∧
    (∃ b xs,m.following.category=.goods (.short b xs true)) ∧
    m.before.pointers.written.contract=some m.oldSite ∧
    m.following.pointers.written.contract=some m.newSite := by
  have p (c) : pickup c=true ↔ ∃ b xs,c=.goods (.short b xs true) := by
    cases c with
    | goods a => cases a <;> simp [pickup] <;> split <;> simp_all
    | _ => simp [pickup]
  simp [agreedRoute,p,and_assoc]

def direction (m : Move) (x : Trip) :=
  match x.purpose with
  | .deliver =>
    m.movedBy==m.before.claim.creditor && m.before.claim.basis==Ground.agreement &&
    m.before.creditorHomeAtBirth==Link.individual m.oldSite &&
    m.before.category==Category.goods (.deliver m.oldSite) &&
    m.following.category==Category.goods (.deliver m.newSite) && destination m x
  | .collectEmpty =>
    m.movedBy==m.before.claim.debtor && m.before.claim.basis==Ground.agreement &&
    m.before.debtorHome.address==m.oldSite && m.following.debtorHome.address==m.newSite &&
    x.arrived.what==toDebtor m.following && (agreedRoute m || fallbackRoute m x)

def Direction (m : Move) (x : Trip) :=
  (x.purpose=.deliver ∧ m.movedBy=m.before.claim.creditor ∧ m.before.claim.basis=.agreement ∧
    m.before.creditorHomeAtBirth=.individual m.oldSite ∧
    m.before.category=.goods (.deliver m.oldSite) ∧
    m.following.category=.goods (.deliver m.newSite) ∧ Target m x) ∨
  (x.purpose=.collectEmpty ∧ m.movedBy=m.before.claim.debtor ∧ m.before.claim.basis=.agreement ∧
    m.before.debtorHome.address=m.oldSite ∧ m.following.debtorHome.address=m.newSite ∧
    x.arrived.what=toDebtor m.following ∧ (agreedRoute m=true ∨ fallbackRoute m x=true))

theorem direction_iff (m x) : direction m x=true ↔ Direction m x := by
  cases h : x.purpose <;> simp [direction,Direction,h,target_iff,and_assoc]

def assessed (m : Move) (t : Moment) (e : Extra) (x : Trip) :=
  if arrival m t e x && direction m x
  then some (cost .quote m t e,risk .quote m t e)
  else none

theorem assessed_iff (m t e x out danger) : assessed m t e x=some (out,danger) ↔
    Arrival m t e x ∧ Direction m x ∧
    cost .quote m t e=out ∧ risk .quote m t e=danger := by
  unfold assessed
  split
  · next h =>
    rw [Bool.and_eq_true,arrival_iff,direction_iff] at h
    simp [h.1,h.2]
  · next h =>
    rw [Bool.and_eq_true,arrival_iff,direction_iff] at h
    exact ⟨(fun q => by cases q),fun ⟨a,b,_⟩ => False.elim (h ⟨a,b⟩)⟩

theorem roles (m t e x a b n danger)
    (h : assessed m t e x=some (some (a,b,n),danger)) :
    a=x.arrived.what.whom ∧ b=x.arrived.what.who ∧ a≠b ∧
    0<n ∧ e.baseCost+n=e.totalCost ∧
    ((x.purpose=.deliver ∧ a=m.before.claim.creditor ∧ b=m.before.claim.debtor) ∨
     (x.purpose=.collectEmpty ∧ a=m.before.claim.debtor ∧ b=m.before.claim.creditor)) := by
  obtain ⟨⟨_,⟨ne,alt⟩,_,_,_,_,u,v,_⟩,k,j,_⟩ := (assessed_iff ..).mp h
  obtain ⟨_,_,_,pos,eq,rfl,rfl⟩ := (cost_iff ..).mp j
  refine ⟨v.symm,u.symm,ne,pos,eq,?_⟩
  rcases k with ⟨p,g,_⟩|⟨p,g,_⟩
  · rcases alt with r|r
    · exact .inl ⟨p,r⟩
    · exact False.elim (ne (g.trans r.2.symm))
  · rcases alt with r|r
    · exact False.elim (ne (g.trans r.2.symm))
    · exact .inr ⟨p,r⟩
end Dogma.Venue.Journey
