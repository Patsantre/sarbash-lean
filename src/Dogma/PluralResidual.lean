import Dogma.PluralTransfer
set_option autoImplicit false
namespace Dogma.Plural.External
open Active

theorem enough (x d k n) (t : ticks x.c d k=some n) (a : Valid x) :
    satisfied x d k=true ↔
    ∀ v, Respects x (entries x d k) v → n-value v (entries x d k)=0 := by
  simp only [satisfied,(checked ..).mpr a,t,Option.any,Bool.true_and,decide_eq_true_eq]
  constructor
  · intro m v w;have l := lower _ _ _ w;omega
  intro u
  have c := u _ (attainable x _).1
  rw [(attainable ..).2] at c
  omega

theorem certainZero (x d k) : outsideBalance x d k=some 0 ↔ satisfied x d k=true := by
  cases e : satisfied x d k
  · simp only [outsideBalance,e,Bool.false_eq_true,if_false,Option.map_eq_some']
    constructor
    · rintro ⟨z,h,u⟩
      obtain ⟨v,c,_⟩ := (clear ..).mp (actual _ _ _ _ h).1
      have y := (sufficient ..).mpr ⟨(checked ..).mp v,_,c,((reconciled _ _ _ _ h).2.2.2).mp u⟩
      rw [e] at y
      contradiction
    · intro y;cases y
  · simp [outsideBalance,e]

theorem noMoreDebt (x d k) (y : satisfied x d k=true) (m : Nat) : ask x d k m=some false := by
  obtain ⟨v,n,h,l⟩ := (sufficient ..).mp y
  apply (negative ..).mpr
  refine ⟨_,_,(range ..).mpr ⟨v,n,h,rfl,rfl⟩,?_⟩
  by_cases p : m=0
  · exact .inl (by simp [ready,p])
  exact .inr (by omega)

theorem forbidden (x d k n m) (t : ticks x.c d k=some n) (a : Valid x) :
    ask x d k m=some false ↔
      ∀ v, Respects x (entries x d k) v → ¬ (ready x d k m=true ∧ m≤n-value v (entries x d k)) := by
  rw [negative]
  constructor
  · rintro ⟨_,_,u,q⟩ v p ⟨b,mv⟩
    obtain ⟨_,i,c,rfl,rfl⟩ := (range ..).mp u
    obtain rfl := Option.some.inj (c.symm.trans t)
    have y := lower _ _ _ p
    simp [b] at q
    omega
  · intro z
    refine ⟨_,_,(range ..).mpr ⟨a,n,t,rfl,rfl⟩,?_⟩
    have v := z _ (attainable x _).1
    rw [(attainable ..).2] at v
    cases b : ready x d k m <;> simp_all

theorem sameDue (x d k i) (p : fromAll x.c=true)
    (g : about x.c d k=true) (h : about x.c i k=true) :
    outsideBalance x d k=outsideBalance x i k ∧ satisfied x d k=satisfied x i k := by
  obtain ⟨a,b⟩ := payerSide _ _ _ _ p g h
  simp only [outsideBalance,satisfied,a,b,(samePayers _ _ _ _ p g h).2,and_self]

end Dogma.Plural.External
