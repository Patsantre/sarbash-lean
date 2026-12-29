import Dogma.RestitutionSubstitute
import Dogma.Substitute
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.One.History
open Priority




inductive Result where
  | noBasis | otherRule | protectedInterest | otherProperty | noTransfer
  | malformed | different | ended (whenAt : Moment)
  deriving DecidableEq, Repr

def context (x : Item Delivery) (q : Inquiry) (a : Item Pact) :=
  if x.what.giver=x.what.recipient ∨ x.what.units=0 then some Result.noBasis
  else if !accesses .restitution .substitution q then some .otherRule
  else if a.what.accord.harmsOthers || a.what.accord.harmsPublic then some .protectedInterest
  else if !inKind a.what.accord.exchange then some .otherProperty
  else none

def consider (x : Item Delivery) (q : Inquiry) (a : Item Pact)
    (opt : Option (Item Delivery)) (t : Moment) : Result :=
  match context x q a with
  | some z => z
  | none =>
    match opt with
    | none => .noTransfer
    | some y =>
      if !y.time.through t then .noTransfer
      else if !connected x a y t then .malformed
      else if Substitute.ends (Gain.restore x) (asEpisode a y) t then .ended y.time
      else .different

theorem ready_iff (x q a) : context x q a=none ↔
    x.what.giver≠x.what.recipient ∧ 0<x.what.units ∧
    mayAgree q a.what.accord=true ∧ inKind a.what.accord.exchange=true := by
  unfold context
  simp [mayAgree,Nat.pos_iff_ne_zero,and_assoc]
  repeat' first | split | (simp_all;done)
  all_goals rename_i h;rcases h with h|h <;> simp [h]

theorem contextNotEnd (x q a u) : context x q a≠some (.ended u) := by
  unfold context
  repeat' first | split | simp

theorem reported (x q a y t u) :
    consider x q a (some y) t=.ended u ↔
      x.what.giver≠x.what.recipient ∧ 0<x.what.units ∧
      settle x q a y t=some 0 ∧ y.time=u := by
  constructor
  · cases h : context x q a with
    | some z =>
      simp only [consider,h]
      rintro rfl
      exact False.elim (contextNotEnd x q a _ h)
    | none =>
      obtain ⟨proper,n,g,_⟩ := (ready_iff ..).mp h
      simp only [consider,h]
      split
      · simp
      split
      · simp
      next ok =>
        have k : connected x a y t=true := by simpa using ok
        split
        · next e =>
          intro z
          exact ⟨proper,n,(common x a y t q proper n).mpr ⟨k,g,e⟩,Result.ended.inj z⟩
        simp
  rintro ⟨proper,n,ok,rfl⟩
  obtain ⟨k,h,e⟩ := (common x a y t q proper n).mp ok
  have eligible : inKind a.what.accord.exchange=true := by
    have g := ((special k proper n q).mpr ⟨h,e⟩).2.2.2.2.2.2.1
    exact (inKind_iff ..).mpr g
  have byCut := ((connected_iff ..).mp k).2.2.2.2.2.2.2.2.2
  have admitted := (ready_iff ..).mpr ⟨proper,n,h,eligible⟩
  simp [consider,admitted,byCut,k,e]

theorem agreementOnly (x q a t u) : consider x q a none t≠.ended u := by
  cases h : context x q a with
  | none => simp [consider,h]
  | some z =>
    simp only [consider,h]
    rintro rfl
    exact contextNotEnd x q a _ h

theorem noEarlier {x q a y t u} (ok : consider x q a (some y) t=.ended u) :
    a.time.through u=true ∧ u.through t=true ∧
    ∀ s, s.earlier u=true → ∀ v, consider x q a (some y) s≠.ended v := by
  obtain ⟨p,n,g,rfl⟩ := (reported ..).mp ok
  have k := ((common x a y t q p n).mp g).1
  obtain ⟨_,_,_,_,_,_,_,_,w,d⟩ := (connected_iff ..).mp k
  refine ⟨w,d,?_⟩
  intro s h v z
  have before := (reported ..).mp z
  have byThen := ((connected_iff ..).mp
    ((common x a y s q p n).mp before.2.2.1).1).2.2.2.2.2.2.2.2.2
  simp only [Moment.before_iff,Moment.through_iff] at h byThen
  omega

end Dogma.One.History
