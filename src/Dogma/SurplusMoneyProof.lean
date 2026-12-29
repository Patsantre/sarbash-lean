import Dogma.SurplusMoney

set_option autoImplicit false
namespace Dogma.Redress.Release.Later.Extra.Quantity.Separate
open CommonReading

theorem unchanged {ss w s u f t b a}
    (h : New ss w s u f t b a) (fixed : minimum ss f = false) :
    ∃ v ∈ samePart ss s u f t, v.pact = b ∧ recorded w s u f t v = a := by
  obtain ⟨h1,h2,m⟩ := h
  obtain ⟨p,r,e,p1,p2,rfl⟩ := (Quantity.generated ..).mp ((Quantity.allow_iff ..).mpr m)
  obtain ⟨a1,a2,a3,a4,a5,a6,_,k⟩ := p
  refine ⟨⟨b,e,r,r⟩,(part_iff ..).mpr ⟨⟨⟨⟨h1,fixed⟩,a1,a2,a3,a4,a5,a6⟩,h2,p2,p1,?_⟩,rfl⟩,
    rfl,rfl⟩
  change u.onAccount.allows r = true
  rcases k with ⟨j,g|g⟩|⟨j,g⟩ <;> rw [j] at p1 <;> rw [g] <;> cases r <;>
    first | rfl | contradiction



def Valid (ss w s u f t v) (a : Answer) :=
  (Possible ss s u f t v ∧ v.receipt = v.account) ∧
    Recorded w s (applies u f v.pact) f f.decision.time v.receipt v.scope a.initial ∧
    Recorded w s (applies u f v.pact) f t v.receipt v.scope a.current ∧
    a.scope = v.scope ∧
    (a.entitled = true ↔ (applies u f v.pact).rule = .replace ∧ v.scope = true) ∧
    (a.route = .value ↔ Authorized (applies u f v.pact) f v.scope)

theorem valid_iff (ss w s u f t v a) :
    (v ∈ samePart ss s u f t ∧ recorded w s u f t v = a) ↔ Valid ss w s u f t v a := by
  rw [part_iff]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨m,(recorded_iff ..).mp rfl,(recorded_iff ..).mp rfl,rfl,
      by simp [recorded,make,right],choice_iff ..⟩
  rintro ⟨m,i,j,k,l,n⟩
  have d : choice (applies u f v.pact) f v.scope = a.route := by
    rw [← choice_iff] at n
    cases a with
    | mk e b y g z =>
      change y = .value ↔ _ at n
      cases y <;> cases h : choice (applies u f v.pact) f v.scope <;> simp_all
  have g : right (applies u f v.pact) v.scope = a.entitled := by
    apply Bool.eq_iff_iff.mpr
    simp [right,l]
  refine ⟨m,?_⟩
  simp only [recorded,make,(recorded_iff ..).mpr i,(recorded_iff ..).mpr j,d,g]
  cases a
  simp_all only

theorem remaining_iff (ss w s u f t n) :
    remaining ss w s u f t = .one n ↔
    (∃ v a, Valid ss w s u f t v a) ∧
      ∀ v a, Valid ss w s u f t v a → a.current.units = some n := by
  simp only [remaining,one,← valid_iff]
  constructor
  · rintro ⟨⟨v,m⟩,k⟩
    exact ⟨⟨v,_,m,rfl⟩,by rintro j _ ⟨b,rfl⟩; exact k j b⟩
  rintro ⟨⟨v,_,m,_⟩,k⟩
  exact ⟨⟨v,m⟩,fun a h => k a _ ⟨h,rfl⟩⟩

theorem noPact {ss s u f t}
    (present : ∃ v, Possible ss s u f t v)
    (notSpecial : ∀ v, Possible ss s u f t v → ¬Authorized (applies u f v.pact) f v.scope) :
    effect ss s u f t = .one (both s f t,false) := by
  refine (effect_iff ..).mpr ⟨present,fun v h => ⟨both_iff ..,?_⟩⟩
  exact iff_of_false Bool.false_ne_true (fun m => notSpecial v h m.1)

theorem exception {ss s u f t z} (h : effect ss s u f t = .one (z,true)) :
    (∃ v, Possible ss s u f t v) ∧
      ∀ v, Possible ss s u f t v → v.pact = true ∧ u.clause.pact.deal = f.order.claim.deal ∧
        u.clause.pact.debt = f.order.claim.key ∧
        Full s f ((applies u f v.pact).payUntil.time f t) := by
  obtain ⟨a,g⟩ := (effect_iff ..).mp h
  refine ⟨a,fun v k => ?_⟩
  obtain ⟨⟨i,r,_⟩,j⟩ := (g v k).2.mp rfl
  have z := (Extra.pact_iff u f v.pact k.1.2.2.1).mp
    ⟨v.scope,k.2.2.1,by simp [right,i,r]⟩
  exact ⟨z.1,z.2.1,z.2.2.1,j⟩

end Dogma.Redress.Release.Later.Extra.Quantity.Separate
