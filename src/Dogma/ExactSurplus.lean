import Dogma.ReleaseExcessLaw



set_option autoImplicit false
namespace Dogma.Redress.Release.Later.Extra.Quantity
open PlaceRelease (Pact Pattern)
open Chattel (Election)

structure Terms where
  order : Quality.Order
  exactSize : Bool
  deriving Repr, DecidableEq

abbrev Signatures := List (Person × Terms)

def confirmed (ss : Signatures) (f : Accepted.File) :=
  f.order.claim.debtor != f.order.claim.creditor &&
    decide ((f.order.claim.debtor,Terms.mk f.order true) ∈ ss) &&
    decide ((f.order.claim.creditor,Terms.mk f.order true) ∈ ss)

def Bound (ss : Signatures) (f : Accepted.File) :=
  f.order.claim.debtor ≠ f.order.claim.creditor ∧
  (f.order.claim.debtor,Terms.mk f.order true) ∈ ss ∧
  (f.order.claim.creditor,Terms.mk f.order true) ∈ ss

theorem confirmed_iff (ss f) : confirmed ss f = true ↔ Bound ss f := by
  simp [confirmed,Bound,and_assoc]

def checkMore (s : Sheet) (p : Policy) (q : Evidence) (f : Accepted.File) (t : Moment) :=
  decide (0 < f.order.claim.units ∧ f.order.claim.units < f.goods.act.what.units) &&
  Accepted.entered (portion (Accepted.Back.roll f t)) t && !f.otherGround &&
  PlaceRelease.grade f == .yes && matched s f t && p.scope != .conflict && matchedPart q f

def Additional (s : Sheet) (p : Policy) (q : Evidence) (f : Accepted.File) (t : Moment) :=
  0 < f.order.claim.units ∧ f.order.claim.units < f.goods.act.what.units ∧
    Accepted.Frame (portion (Accepted.Back.roll f t)) t ∧ f.otherGround=false ∧
    PlaceRelease.grade f = .yes ∧ Assigned s f t ∧ p.scope ≠ .conflict ∧ Taken q f

theorem checkMore_iff (s p q f t) : checkMore s p q f t=true ↔ Additional s p q f t := by
  simp [checkMore,matchedPart,Additional,Taken,Accepted.entered_iff,
    matched_iff,and_assoc]

def allow (v : Accepted.View) (s : Sheet) (p : Policy) (q : Evidence)
    (f : Accepted.File) (t : Moment) : List Answer :=
  if checkMore s p q f t then
    f.decision.what.finalReceipt.options.bind fun r => p.scope.options.map (make v s p f t r)
  else []

def Grounded (v : Accepted.View) (s : Sheet) (p : Policy) (q : Evidence)
    (f : Accepted.File) (t : Moment) (a : Answer) :=
  Additional s p q f t ∧ p.scope.allows a.scope=true ∧
    (a.entitled=true ↔ p.rule=.replace ∧ a.scope=true) ∧
    (a.route=.value ↔ Authorized p f a.scope) ∧
    ∃ r, f.decision.what.finalReceipt.allows r=true ∧
      Recorded v s p f f.decision.time r a.scope a.initial ∧ Recorded v s p f t r a.scope a.current

theorem generated (v s p q f t a) : a ∈ allow v s p q f t ↔
    Additional s p q f t ∧ ∃ r e, f.decision.what.finalReceipt.allows r=true ∧
      p.scope.allows e=true ∧ make v s p f t r e=a := by
  simp only [allow,←checkMore_iff]
  split
  · next h =>
    simp only [Joint.collect,List.mem_map,Evidence.option_iff,h,true_and]
    exact ⟨fun ⟨r,g,e,k,j⟩ => ⟨r,e,g,k,j⟩,fun ⟨r,e,g,k,j⟩ => ⟨r,g,e,k,j⟩⟩
  · next h => simp [h]

theorem allow_iff (v s p q f t a) :
    a ∈ allow v s p q f t ↔ Grounded v s p q f t a := by
  rw [generated]
  constructor
  · rintro ⟨ok,r,e,hr,he,rfl⟩
    exact ⟨ok,he,by simp only [make,right,Bool.and_eq_true,beq_iff_eq],choice_iff ..,r,hr,
      (recorded_iff ..).mp rfl,(recorded_iff ..).mp rfl⟩
  · rcases a with ⟨e,b,c,x,y⟩
    simp only [Grounded,← recorded_iff,← choice_iff]
    rintro ⟨ok,he,hb,hc,r,hr,rfl,rfl⟩
    have w : c = choice p f e := by
      cases c <;> cases eq : choice p f e <;> simp_all
    have g : b = right p e := by rw [Bool.eq_iff_iff]; simpa [right] using hb
    exact ⟨ok,r,e,hr,he,by rw [g,w]; rfl⟩


def expanded (v s) (u : Instruction) (f t) :=
  u.clause.pact.existsForParties.options.bind fun b =>
    (allow v s (applies u f b) u.onAccount f t).map (Prod.mk b)


def run (ss : Signatures) (v s u f t) :=
  Extra.run v s u f t ++ (if confirmed ss f then expanded v s u f t else [])

def New (ss : Signatures) (v s) (u : Instruction) (f t b a) :=
  Bound ss f ∧ u.clause.pact.existsForParties.allows b = true ∧
    Grounded v s (applies u f b) u.onAccount f t a

theorem run_iff (ss v s u f t b a) :
    (b,a) ∈ run ss v s u f t ↔ (b,a) ∈ Extra.run v s u f t ∨ New ss v s u f t b a := by
  rw [run,Joint.append]
  apply or_congr Iff.rfl
  unfold New
  rw [←confirmed_iff]
  split
  · next h =>
    simp only [expanded,Joint.collect,List.mem_map,Evidence.option_iff,allow_iff,h,true_and]
    constructor
    · rintro ⟨j,e,y,k,z⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
      exact ⟨e,k⟩
    · rintro ⟨j,k⟩
      exact ⟨b,j,a,k,rfl⟩
  next h => simp [h]

theorem additional {ss v s u f t b a} (h : New ss v s u f t b a) :
    ¬ Accepted.Proper f ∧ PlaceRelease.grade f = .yes ∧
    ¬ ∃ c y, (c,y) ∈ Extra.run v s u f t := by
  have g := h.2.2.1
  have high := g.2.1
  have good := g.2.2.2.2.1
  refine ⟨fun z => (Nat.ne_of_gt high) z.1.2.1,good,?_⟩
  rintro ⟨c,y,m⟩
  have no := ((Extra.extra_iff _ _ _ _ _ _ _ high).mp m).2.1.2.2.2.2.1
  have q := (PlaceRelease.grade_no_iff ..).mpr no
  rw [good] at q
  contradiction

theorem prior {v s u f t b a} (m : (b,a) ∈ Extra.run v s u f t) (ss) :
    run ss v s u f t = Extra.run v s u f t := by
  have empty : (if confirmed ss f then expanded v s u f t else []) = [] := by
    cases k : (if confirmed ss f then expanded v s u f t else []) with
    | nil => rfl
    | cons r rs =>
      obtain ⟨x,y⟩ := r
      have q : (x,y) ∈ (if confirmed ss f then expanded v s u f t else []) := by
        rw [k]; exact .head _
      split at q
      · next z =>
        simp only [expanded,Joint.collect,List.mem_map,Evidence.option_iff,allow_iff] at q
        obtain ⟨w,h,r,g,_⟩ := q
        have n : New ss v s u f t w r := ⟨(confirmed_iff ..).mp z,h,g⟩
        exact False.elim ((additional n).2.2 ⟨b,a,m⟩)
      · cases q
  rw [run,empty,List.append_nil]

end Dogma.Redress.Release.Later.Extra.Quantity
