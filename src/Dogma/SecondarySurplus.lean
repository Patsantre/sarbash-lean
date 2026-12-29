import Dogma.SecondaryPrefixLimits



set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Presentation.Prefix.Surplus
open Offset Register

def extra (a : Docket) (s : Ledger) (e : Event) : Option Nat := do
  let .payment y := e.what | none
  let c := a.facts.principal
  if a.facts.birth.through e.time && c.b.direct ⟨e.uid,e.deal,e.time,y⟩ &&
    decide (room s c<y.units) then some (y.units-room s c) else none

def Excess (a : Docket) (s : Ledger) (e : Event) (n : Nat) :=
  let c := a.facts.principal
  ∃ y,e.what=.payment y ∧ a.facts.birth.through e.time=true ∧
    Qualifies c.b ⟨e.uid,e.deal,e.time,y⟩ ∧ 0<n ∧ y.units=room s c+n

theorem exactPayment (a s e n) : extra a s e=some n ↔ Excess a s e n := by
  cases k : e.what with
  | delivery => simp [extra,Excess,k]
  | payment y =>
    simp [extra,Excess,k,←direct_iff,and_assoc]
    intros
    omega

def fill (a : Docket) (s : Ledger) :=
  let k := a.facts.principal
  Register.apply s (.paid k.b.key (room s k))

theorem filled (a s) (u : used s a.facts.principal.b.key≤a.facts.principal.b.units) :
    used (fill a s) a.facts.principal.b.key=a.facts.principal.b.units := by
  simp [fill,used,Register.apply,room] at *
  omega

def run (v : View) (a : Docket) (w : World) : Ledger → List Event → Option (Ledger × Nat)
  | s,[] => some (s,0)
  | s,e::es =>
    match Quota.post v.quota v.law a w s e with
    | some c => run v a w (Register.apply s c) es
    | none => do
      let n ← extra a s e
      let q ← run v a w (fill a s) es
      some (q.1,n+q.2)

inductive Course (v : View) (a : Docket) (w : World) :
    Ledger → List Event → Ledger → Nat → Prop where
  | done (s) : Course v a w s [] s 0
  | step {s e es k u n} (p : Quota.post v.quota v.law a w s e=some k)
      (rest : Course v a w (Register.apply s k) es u n) :
      Course v a w s (e::es) u n
  | over {s e es k u n} (p : Quota.post v.quota v.law a w s e=none)
      (cash : Excess a s e k) (rest : Course v a w (fill a s) es u n) :
      Course v a w s (e::es) u (k+n)

theorem account (v a w s es u n) :
    run v a w s es=some (u,n) ↔ Course v a w s es u n := by
  constructor
  · induction es generalizing s n with
    | nil =>
      intro k
      cases Option.some.inj k
      exact .done _
    | cons e es ih =>
      rw [run]
      cases h : Quota.post v.quota v.law a w s e with
      | some k => exact fun g => .step h (ih _ _ g)
      | none =>
        simp only [bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq]
        rintro ⟨k,g,⟨z,q⟩,p,rfl,rfl⟩
        exact .over h ((exactPayment ..).mp g) (ih _ _ p)
  intro h
  induction h with
  | done => rfl
  | step p _ ih => rw [run,p];exact ih
  | over p k _ ih => simp [run,p,(exactPayment ..).mpr k,ih,Bind.bind,Option.bind]

theorem unchanged (v a w s es u) :
    run v a w s es=some (u,0) ↔ Quota.play v.quota v.law a w s es=some u := by
  induction es generalizing s with
  | nil => simp [run,Quota.play]
  | cons e es ih =>
    rw [run,Quota.play]
    cases Quota.post v.quota v.law a w s e with
    | some k => exact ih _
    | none =>
      simp only [bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨n,m,y,_,_,z⟩
        obtain ⟨_,_,_,_,h,_⟩ := (exactPayment ..).mp m
        omega
      rintro ⟨_,k,_⟩
      contradiction

theorem respect {v a w s es u n} (h : Course v a w s es u n)
    (ok : Lawful (Quota.book v.quota v.law a w) s) (q : Quota.Limited v.quota a.facts w s) :
    let c := a.facts.principal
    Lawful (Quota.book v.quota v.law a w) u ∧ Quota.Limited v.quota a.facts w u ∧
      used s c.b.key ≤ used u c.b.key ∧
      (0<n → used u c.b.key=c.b.units) := by
  let c := a.facts.principal
  have own : (Quota.book v.quota v.law a w).rights c.b.key=some c := by
    simp [c,Quota.book,registry]
  induction h with
  | done => exact ⟨ok,q,Nat.le_refl _,by intro h;omega⟩
  | @step s e _es k u n p _ ih =>
    obtain ⟨d,_,_,g,x⟩ := (Quota.post_iff ..).mp p
    have extra := Quota.trimmedBound _ _ _ _ d q
    rw [g] at extra
    obtain ⟨l,f,r,m⟩ := ih (safePost ok x) extra
    have b := increases s k c.b.key
    exact ⟨l,f,Nat.le_trans (Nat.add_le_add b.1 b.2.1) r,m⟩
  | @over s _e _es k u n _ _ _ ih =>
    have openBound := ok _ _ own
    have changed := filled a s openBound
    have valid : Lawful (Quota.book v.quota v.law a w) (fill a s) := by
      intro j f m
      by_cases b : j=c.b.key
      · subst j
        cases Option.some.inj (own.symm.trans m)
        exact Nat.le_of_eq changed
      simpa [fill,Register.apply,used,show j≠a.facts.principal.b.key from b] using (ok j f m)
    obtain ⟨l,f,r,_⟩ := ih valid q
    have eq : used u c.b.key=c.b.units := Nat.le_antisymm (l _ _ own) (changed ▸ r)
    exact ⟨l,f,by rw [eq];exact openBound,fun _ => eq⟩
end Dogma.Secondary.Means.Instant.Presentation.Prefix.Surplus
