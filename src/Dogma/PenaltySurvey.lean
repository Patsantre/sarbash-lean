import Dogma.PenaltyKinds




set_option autoImplicit false
namespace Dogma.Forfeit.Law.File.Frequency
def observedCount (xs : List Clause) (g : Trigger) :=
  (xs.filter fun x => x.named==g).length
def most (xs : List Clause) :=
  [Trigger.missing,.abstain,.quality,.any].all fun g =>
    decide (observedCount xs g<observedCount xs .delay)
def maxOrTie (xs : List Clause) :=
  [Trigger.missing,.abstain,.quality,.any].all fun g =>
    decide (observedCount xs g≤observedCount xs .delay)
structure Count where
  size : Nat
  delay : Nat
  amongLeaders : Bool
  first : Bool
  majority : Bool
  deriving DecidableEq, Repr
def summarize (xs : List Clause) : Option Count :=
  let d := observedCount xs .delay
  if 0<xs.length ∧ EventKeys.distinct (xs.map Clause.id)=true ∧ xs.all qualified=true then
    some ⟨xs.length,d,maxOrTie xs,most xs,decide (xs.length<2*d)⟩
  else none

theorem ranking (xs) : most xs=true ↔
    ∀ g : Trigger, g≠.delay → observedCount xs g<observedCount xs .delay := by
  simp only [most,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro p g h; apply p; cases g <;> simp_all
  · intro p g h; apply p; intro e; simp [e] at h
theorem leaders (xs) : maxOrTie xs=true ↔
    ∀ g : Trigger, observedCount xs g≤observedCount xs .delay := by
  simp only [maxOrTie,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro p g
    by_cases h : g=.delay
    · rw [h];exact Nat.le_refl _
    · apply p; cases g <;> simp_all
  · exact fun p g _ => p g

theorem record (xs y) : summarize xs=some y ↔
    0<xs.length ∧ EventKeys.Unique (xs.map Clause.id) ∧ (∀ x ∈ xs, proper x) ∧
    y=⟨xs.length,observedCount xs .delay,maxOrTie xs,most xs,
        decide (xs.length<2*observedCount xs .delay)⟩ := by
  simp [summarize,EventKeys.distinct_iff,List.all_eq_true,clause,and_assoc,eq_comm (a:=y)]
theorem meaning (xs y) (h : summarize xs=some y) :
    (y.amongLeaders=true ↔ ∀ g, observedCount xs g≤y.delay) ∧
    (y.first=true ↔ ∀ g, g≠.delay → observedCount xs g<y.delay) ∧
    (y.majority=true ↔ y.size<2*y.delay) := by
  obtain ⟨_,_,_,rfl⟩ := (record ..).mp h
  exact ⟨leaders _,ranking _,decide_eq_true_iff _⟩



theorem content (xs y x k b e) (h : summarize xs=some y) (i : x ∈ xs)
    (a : observed b k=some e) :
    Source.ruleAt x.page e x.basis=.chosen x.rate ↔ Kind x.named k b :=
  kind x b k e (((record ..).mp h).2.2.1 x i) a
end Dogma.Forfeit.Law.File.Frequency
