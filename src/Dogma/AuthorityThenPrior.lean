import Dogma.AuthorityThen
import Dogma.CessionAuthority

set_option autoImplicit false
namespace Dogma.Cession.AuthorityThen
open Holder.Document






def legalTime (v : Bargains.Voices) (r : Bargains.Rule) (law : Option Bargains.Rule)
    (pos : Nat) : Option Moment :=
  (fun day => Moment.mk day pos) <$> Bargains.day v r law

theorem legalTime_iff (v r law pos d) :
    legalTime v r law pos = some d ↔
    d.pos = pos ∧ ∃ a u w, v.give = some u ∧ v.take = some w ∧ max u w = a ∧
      Bargains.Trigger a d.day (law.getD r) := by
  cases d
  rw [legalTime, Option.map_eq_some]
  simp only [Moment.mk.injEq, Bargains.passage]
  constructor
  · rintro ⟨_,⟨a,⟨u,w,k,l,e⟩,h⟩,rfl,rfl⟩
    exact ⟨rfl,a,u,w,k,l,e,h⟩
  · rintro ⟨rfl,a,u,w,k,l,e,h⟩
    exact ⟨_,⟨a,⟨u,w,k,l,e⟩,h⟩,rfl,rfl⟩

def prior (b : Book) (a c : Sale) (cut seen : Moment) :=
  c.doc.m.date.through cut && cut.through seen &&
  a.doc.right == c.doc.right && (post b a seen).isSome &&
  Warranty.matched c.doc.m (.prior a.doc.m)

def Prior (b : Book) (a c : Sale) (cut seen : Moment) :=
  c.doc.m.date.through cut = true ∧ cut.through seen = true ∧
  a.doc.right = c.doc.right ∧ (∃ z ys, Posted b a seen z ys) ∧
  Priority.sameSource a.doc.m c.doc.m = true ∧ a.doc.m.date.earlier c.doc.m.date = true

theorem posted_iff (b a seen) :
    (post b a seen).isSome = true ↔ ∃ z ys, Posted b a seen z ys := by
  simp only [← post_iff]
  cases h : post b a seen with
  | none => simp
  | some p => cases p; simp

theorem prior_iff (b a c cut seen) :
    prior b a c cut seen = true ↔ Prior b a c cut seen := by
  simp [prior, Prior, Warranty.matched, Priority.sameSource, posted_iff, and_assoc]

theorem prior_compatible (b a c cut seen) :
    prior b a c cut seen = Warranty.matched c.doc.m (.prior a.doc.m) ↔
    Warranty.matched c.doc.m (.prior a.doc.m) = false ∨
      c.doc.m.date.through cut = true ∧ cut.through seen = true ∧
      a.doc.right = c.doc.right ∧ ∃ z ys, Posted b a seen z ys := by
  cases h : Warranty.matched c.doc.m (.prior a.doc.m) <;>
    simp [prior, h, posted_iff, and_assoc]

theorem priority_iff (b a c cut seen) (diff : a.doc.m ≠ c.doc.m) :
    prior b a c cut seen = true ↔
      c.doc.m.date.through cut = true ∧ cut.through seen = true ∧
      a.doc.right = c.doc.right ∧ (∃ z ys, Posted b a seen z ys) ∧
      a.doc.m ∈ Priority.first [a.doc.m,c.doc.m] ∧ a.doc.m.next ≠ c.doc.m.next := by
  simp [prior, posted_iff, Priority.former _ _ diff, and_assoc]



theorem spent (xs r p ys) (ok : portfolio xs r .creditor p = some ys) : r ∉ ys := by
  obtain ⟨_,_,diff,_,_,_,rfl⟩ := (portfolio_iff ..).mp ok
  intro mem
  obtain ⟨b,_,eq⟩ := List.mem_map.mp mem
  split at eq
  · exact diff (congrArg Bond.creditor eq)
  · next h => exact h eq


def nextBook (c : Sale) (seen : Moment) (ys : List Bond) : Book :=
  ⟨c.doc.m.date,seen,ys⟩

theorem cannotRepeat (b a c seen z ys)
    (first : post b a seen = some (z,ys)) (same : a.doc.right = c.doc.right) :
    post (nextBook c seen ys) c seen = none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,port⟩ := (post_iff ..).mp first
  cases h : post (nextBook c seen ys) c seen with
  | none => rfl
  | some p =>
    obtain ⟨s,us⟩ := p
    have member : c.doc.right.b ∈ ys := (combined _ _ _ s us h).2.1
    rw [← same] at member
    exact (spent _ _ _ _ port member).elim

theorem history (b a c cut seen) (h : prior b a c cut seen = true) :
    ∃ z ys, post b a seen = some (z,ys) ∧
      z.atDate.earlier c.doc.m.date = true ∧
      replace c.doc.right.b .creditor a.doc.m.next ∈ ys ∧
      c.doc.right.b ∉ ys ∧ z.prior.b.units = 0 ∧
      post (nextBook c seen ys) c seen = none := by
  obtain ⟨_,_,same,⟨z,ys,ok⟩,_,early⟩ := (prior_iff ..).mp h
  have first := (post_iff ..).mpr ok
  obtain ⟨_,_,_,date,_,empty,_⟩ := combined _ _ _ _ _ first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,port⟩ := ok
  rw [same] at port
  exact ⟨z,ys,first,date.symm ▸ early,(acquired _ _ _ _ _ port).2.1,
    spent _ _ _ _ port,empty,cannotRepeat _ _ _ _ _ _ first same⟩

end Dogma.Cession.AuthorityThen
