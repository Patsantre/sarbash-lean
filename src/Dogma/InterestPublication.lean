import Dogma.StartInterest



set_option autoImplicit false
namespace Dogma.Overdue.PublicationFile
open Overlap (Rates)
structure Residence where
  holder : Forum
  first : Nat
  last : Nat
  known : Moment
  accepted : Evidence
  deriving Repr, DecidableEq

structure Papers where
  place : Residence
  rates : Rates
  deriving Repr, DecidableEq

def situated (b : Bond) (s : Moment) (d : Nat) (f : Papers) :=
  f.place.holder==f.rates.forum && f.place.holder.creditor==b.creditor &&
    decide (f.place.first≤d ∧ d≤f.place.last) && f.place.known.through s &&
    f.place.accepted==Evidence.yes

inductive Path where
  | normal
  | exceptional (x : Special)
  | unresolved
  deriving Repr, DecidableEq

def route (b : Bond) (s d : Nat) (x : Option Special) :=
  match x with
  | none => Path.normal
  | some u =>
    if u.debt != b || u.source==Origin.act || d<u.first || u.last<d then .normal
    else if s<u.known || s<d then .unresolved
    else match u.justified with
      | .yes => .exceptional u
      | .no => .normal
      | _ => .unresolved

theorem special (b s d x u) :
    route b s d x=.exceptional u ↔ x=some u ∧ u.debt=b ∧
      u.source≠.act ∧ u.first≤d ∧ d≤u.last ∧ u.known≤s ∧ d≤s ∧ u.justified=.yes := by
  cases x with
  | none => simp [route]
  | some a =>
    constructor
    · simp only [route]
      split
      · intro h;contradiction
      next h =>
        split
        · intro h;contradiction
        next g =>
          simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at h g
          cases e : a.justified <;> simp
          rintro rfl
          exact ⟨rfl,by exact Classical.byContradiction fun z => h (.inl (.inl (.inl z))),
            fun z => h (.inl (.inl (.inr z))),by omega,by omega,by omega,by omega,e⟩
    rintro ⟨eq,p,q,w,j,k,t,z⟩
    cases eq
    simp [route,p,q,Nat.not_lt.mpr w,Nat.not_lt.mpr j,Nat.not_lt.mpr k,Nat.not_lt.mpr t,z]

def rate (b : Bond) (s : Moment) (f : Papers) (d : Nat) : Option Nat :=
  match route b s.day d f.rates.special with
  | .normal =>
      if situated b s d f then published b f.rates.forum .book s.day f.rates.table d else none
  | .exceptional x => some x.rate
  | .unresolved => none

def Statement (b : Bond) (s : Moment) (f : Papers) (d n : Nat) :=
  ∃ q ∈ f.rates.table, b.creditor=f.rates.forum.creditor ∧ b.object=.money q.currency ∧
    q.market=f.rates.forum.home.address ∧ q.issuer=true ∧ q.product=.retailDeposit ∧
    q.lo≤d ∧ d≤q.hi ∧ q.known≤s.day ∧ d≤s.day ∧ q.rate=n

theorem ordinary (b) (s : Moment) (f : Papers) (d n) (h : route b s.day d f.rates.special=.normal) :
    rate b s f d=some n ↔
    f.place.holder=f.rates.forum ∧ f.place.holder.creditor=b.creditor ∧
    f.place.first≤d ∧ d≤f.place.last ∧ f.place.known.through s=true ∧
    f.place.accepted=.yes ∧ Statement b s f d n ∧ ∀ m, Statement b s f d m → m=n := by
  rw [rate,h]
  simp only [Defects.if_result,confirmed,required,Statement,situated,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]

theorem old (l : Book) (s f d) (k : situated l.reason.debt s d f=true) :
    rate l.reason.debt s f d=Overlap.ratesAt l s f.rates d := by
  cases h : f.rates.special with
  | none => simp [rate,Overlap.ratesAt,selection,route,h,k]
  | some a =>
    by_cases m : (a.debt≠l.reason.debt ∨ a.source=.act ∨ d<a.first ∨ a.last<d)
    · simp [rate,Overlap.ratesAt,selection,route,h,k,or_assoc,m]
    by_cases t : s.day<a.known ∨ s.day<d
    · simp [rate,Overlap.ratesAt,selection,route,h,k,or_assoc,m,t]
    cases u : a.justified <;> simp [rate,Overlap.ratesAt,selection,route,h,k,or_assoc,m,t,u]

theorem missing (b s f d n) (p : rate b s f d=some n)
    (h : ¬ Statement b s f d n) :
    ∃ u, f.rates.special=some u ∧ u.debt=b ∧ u.source≠.act ∧
      u.first≤d ∧ d≤u.last ∧ u.known≤s.day ∧ d≤s.day ∧ u.justified=.yes ∧ u.rate=n := by
  cases r : route b s.day d f.rates.special with
  | normal =>
    exact False.elim (h ((ordinary _ _ _ _ _ r).mp p).2.2.2.2.2.2.1)
  | unresolved => rw [rate,r] at p;contradiction
  | exceptional u =>
    obtain ⟨t,k,z,i,j,m,w,l⟩ := (special ..).mp r
    rw [rate,r] at p
    exact ⟨u,t,k,z,i,j,m,w,l,Option.some.inj p⟩
end Dogma.Overdue.PublicationFile
