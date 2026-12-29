import Dogma.JoinedInquiry
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

namespace Dogma.Public.Casebook.Inquiry
open Joined Joined.Payments

def complete (a : Amounts) : List Demand :=
  [(.setoff,some a.setoff),(.debt,some a.unpaid),(.cover,a.remainingCover),
   (.protectedClaim,some a.protectedByClaim),(.protectedAll,some a.protectedInFull),
   (.collectClaim,a.collectibleByClaim),(.collectAll,a.collectibleInFull)]

theorem complete_iff (a z) : Meets (complete a) z ↔ amounts z=a := by
  rw [←test_iff]
  cases a
  unfold test
  cases _am : amounts z
  simp [complete,List.all,value,and_assoc]

theorem original (f a) : compatible f a=true ↔ Fits f (complete a) true := by
  rw [Casebook.possible]
  simp only [Fits,complete_iff,iff_true]

theorem noCross (f : File) (qs rs : List Demand) :
    Fits f (qs++rs) true ↔ ∃ z,
      z ∈ witnesses f qs true ∧ z ∈ witnesses f rs true := by
  have union (z : Line) : Meets (qs++rs) z ↔ Meets qs z ∧ Meets rs z := by
    rw [←test_iff,←test_iff,←test_iff]
    unfold test
    induction qs with
    | nil => simp [List.all]
    | cons d ds ih => simp [List.all,ih,and_assoc]
  simp only [Fits,union,witness_iff,iff_true]
  constructor
  · rintro ⟨z,h,a,b⟩
    exact ⟨z,⟨h,a⟩,h,b⟩
  · rintro ⟨z,⟨h,a⟩,_,b⟩
    exact ⟨z,h,a,b⟩

theorem visible (f qs) : Fits f qs true ↔
    ∃ a, compatible f a=true ∧ ∀ d ∈ qs, value a d.1=d.2 := by
  constructor
  · rintro ⟨z,h,t⟩
    exact ⟨amounts z,(Casebook.possible ..).mpr ⟨z,h,rfl⟩,t.mpr rfl⟩
  · rintro ⟨a,h,m⟩
    obtain ⟨z,u,rfl⟩ := (Casebook.possible ..).mp h
    exact ⟨z,u,⟨fun _ => rfl,fun _ => m⟩⟩

theorem allFields (f qs) : status f qs=.necessary ↔
    (∃ a, compatible f a=true) ∧ ∀ a, compatible f a=true → ∀ d∈qs, value a d.1=d.2 := by
  rw [needed]
  constructor
  · rintro ⟨⟨z,h⟩,every⟩
    refine ⟨⟨_, (Casebook.possible ..).mpr ⟨z,h,rfl⟩⟩,?_⟩
    intro a ok
    obtain ⟨w,k,rfl⟩ := (Casebook.possible ..).mp ok
    exact every w k
  · rintro ⟨⟨a,h⟩,every⟩
    obtain ⟨z,t,rfl⟩ := (Casebook.possible ..).mp h
    exact ⟨⟨z,t⟩,fun w k => every (amounts w) ((Casebook.possible ..).mpr ⟨w,k,rfl⟩)⟩



theorem depends (f qs z) (m : z ∈ witnesses f qs true) :
    z.withinClaim=Backstop.according f.events.original f.defences z.history.preserved ∧
    z.entireBalance=Backstop.according f.events.original f.defences z.broad ∧
    taken z.history.firstPart.entries + z.history.setoff.used +
      taken z.history.secondPart.entries + z.history.written =
        f.events.original.principal.amount := by
  have v := ((witness_iff ..).mp m).1
  obtain ⟨_,_,_,_,_,_,_,u,t⟩ := v
  have g := (Casebook.exact ..).mpr ((witness_iff ..).mp m).1
  have h := ((Backstop.included ..).mp g).1
  exact ⟨u,t,(books _ _ _ h).2.2.2.1⟩
end Dogma.Public.Casebook.Inquiry
