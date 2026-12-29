import Dogma.ReleaseLater
set_option autoImplicit false
namespace Dogma.Redress.Release.Later.Extra
open PlaceRelease (Pact Pattern)
open Chattel (Election)




structure Instruction where
  clause : Clause
  surplus : List Pattern
  onAccount : Evidence
  deriving Repr, DecidableEq

def applies (u : Instruction) (f : Accepted.File) (a : Bool) :=
  let p := {u.clause.pact with patterns := u.surplus}
  let c := {u.clause with pact := p}
  c.policy f a

def matchedPart (q : Evidence) (f : Accepted.File) :=
  (f.decision.what.finalReceipt==.no && (q==.no || q==.unknown)) ||
    (f.decision.what.finalReceipt==.yes && q==.yes)

def Taken (q : Evidence) (f : Accepted.File) :=
  (f.decision.what.finalReceipt=.no ∧ (q=.no ∨ q=.unknown)) ∨
    (f.decision.what.finalReceipt=.yes ∧ q=.yes)

def checkMore (s : Sheet) (p : Policy) (q : Evidence) (f : Accepted.File) (t : Moment) :=
  decide (0 < f.order.claim.units ∧ f.order.claim.units < f.goods.act.what.units) &&
  Accepted.entered (portion (Accepted.Back.roll f t)) t && !f.otherGround &&
  PlaceRelease.grade f == .no && matched s f t && p.scope != .conflict && matchedPart q f

def Additional (s : Sheet) (p : Policy) (q : Evidence) (f : Accepted.File) (t : Moment) :=
  0 < f.order.claim.units ∧ f.order.claim.units < f.goods.act.what.units ∧
    Accepted.Frame (portion (Accepted.Back.roll f t)) t ∧ f.otherGround=false ∧
    PlaceRelease.Deviation f ∧ Assigned s f t ∧ p.scope ≠ .conflict ∧ Taken q f

theorem checkMore_iff (s p q f t) : checkMore s p q f t=true ↔ Additional s p q f t := by
  simp [checkMore,matchedPart,Additional,Taken,Accepted.entered_iff,
    PlaceRelease.grade_no_iff,matched_iff,and_assoc]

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

def originalCases (v s c f t) :=
  (investigate v s c f t).bind fun r => r.2.cases.map (Prod.mk r.1)

theorem originalCases_iff (v s c f t b a) :
    (b,a) ∈ originalCases v s c f t ↔
      c.pact.existsForParties.allows b=true ∧ Lawful v s (c.policy f b) f t a := by
  rw [←investigate_iff]
  simp only [originalCases,Joint.collect,List.mem_map]
  constructor
  · rintro ⟨⟨k,w⟩,m,z,n,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨w,m,n⟩
  rintro ⟨w,m,n⟩
  exact ⟨(b,w),m,a,n,rfl⟩

def expanded (v s) (u : Instruction) (f t) :=
  u.clause.pact.existsForParties.options.bind fun b =>
    (allow v s (applies u f b) u.onAccount f t).map (Prod.mk b)

def run (v s) (u : Instruction) (f t) :=
  originalCases v s u.clause f t ++ expanded v s u f t

theorem run_iff (v s u f t b a) :
    (b,a) ∈ run v s u f t ↔ u.clause.pact.existsForParties.allows b=true ∧
      (Lawful v s (u.clause.policy f b) f t a ∨
       Grounded v s (applies u f b) u.onAccount f t a) := by
  rw [run,Joint.append,originalCases_iff]
  simp only [expanded,Joint.collect,List.mem_map,Evidence.option_iff,allow_iff]
  constructor
  · rintro (⟨j,k⟩ | ⟨_,j,_,k,h⟩)
    · exact ⟨j,Or.inl k⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨j,Or.inr k⟩
  rintro ⟨j,h|h⟩
  · exact Or.inl ⟨j,h⟩
  · exact Or.inr ⟨b,j,a,h,rfl⟩

end Dogma.Redress.Release.Later.Extra
