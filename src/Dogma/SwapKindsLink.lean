import Dogma.ExchangeBoundaries




set_option autoImplicit false

namespace Dogma.SwapKinds
open Exchange Exchange.Dependency

inductive Reading where
  | influence
  | required
  deriving Repr, DecidableEq

structure Clauses where

  onLeft : Term

  onRight : Term
  deriving Repr, DecidableEq

def Opposite (a z : Bond) : Prop :=
  a.key ≠ z.key ∧ a.deal = z.deal ∧ a.debtor ≠ a.creditor ∧
  a.debtor = z.creditor ∧ a.creditor = z.debtor

theorem Opposite.reverse {a z : Bond} (h : Opposite a z) : Opposite z a := by
  obtain ⟨k,d,i,p,q⟩ := h
  exact ⟨Ne.symm k,d.symm,by rw [←p,←q]; exact Ne.symm i,q.symm,p.symm⟩

def effect (r : Reading) (a z : Bond) (e : Term) : Bool :=
  match r with
  | .influence => pair (fromTerm a z e)
  | .required => pair (strict a z e)

def Reachable (a : Bond) (e : Term) : Prop :=
  ∃ b n, n ≤ a.units ∧ test b n e = true

def Reacts (r : Reading) (a : Bond) (e : Term) : Prop :=
  match r with
  | .influence =>
    ∃ b m n, m ≤ a.units ∧ n ≤ a.units ∧ test b m e = false ∧ test b n e = true
  | .required =>
    (∀ b n, n ≤ a.units → test b n e = true → 0 < n) ∧ Reachable a e

theorem effect_iff (r : Reading) (a z : Bond) (e : Term) :
    effect r a z e = true ↔ Opposite a z ∧ fits a.key e = true ∧ Reacts r a e := by
  cases r with
  | influence => simpa only [Opposite,and_assoc] using relation a z e
  | required =>
    simp only [effect,pair_iff,Linked,strict,Bool.and_eq_true,necessary_iff,Opposite,
      Reacts,Reachable,and_assoc]



def usable (a : Bond) (e : Term) :=
  fits a.key e && (test false a.units e || test true a.units e)

theorem usable_iff (a : Bond) (e : Term) :
    usable a e = true ↔ fits a.key e = true ∧ Reachable a e := by
  rw [usable,Bool.and_eq_true,Bool.or_eq_true]
  apply and_congr Iff.rfl
  constructor
  · rintro (h|h)
    · exact ⟨false,_,Nat.le_refl _,h⟩
    · exact ⟨true,_,Nat.le_refl _,h⟩
  · rintro ⟨b,n,l,h⟩
    have u := monotone e b n _ l h
    cases b
    · exact Or.inl u
    · exact Or.inr u

def usableBoth (a z : Bond) (c : Clauses) :=
  usable z c.onLeft && usable a c.onRight

def Known (a z : Bond) (c : Clauses) :=
  (fits z.key c.onLeft = true ∧ Reachable z c.onLeft) ∧
  (fits a.key c.onRight = true ∧ Reachable a c.onRight)

theorem known_iff (a z : Bond) (c : Clauses) :
    usableBoth a z c = true ↔ Known a z c := by
  simp only [usableBoth,Bool.and_eq_true,usable_iff,Known]

def linked (r : Reading) (a z : Bond) (c : Clauses) :=
  effect r z a c.onLeft || effect r a z c.onRight

def Dependence (r : Reading) (a z : Bond) (c : Clauses) :=
  Reacts r z c.onLeft ∨ Reacts r a c.onRight

theorem linked_iff {a z : Bond} {c : Clauses} (r : Reading)
    (o : Opposite a z) (h : Known a z c) :
    linked r a z c = true ↔ Dependence r a z c := by
  simp only [linked,Bool.or_eq_true,effect_iff,o,o.reverse,h.1.1,h.2.1,true_and,Dependence]

def Constant (a : Bond) (e : Term) : Prop :=
  ∀ b n, n ≤ a.units → test b n e = test b 0 e

theorem constant_iff (a : Bond) (e : Term) :
    ¬ Reacts .influence a e ↔ Constant a e := by
  constructor
  · intro no b n le
    cases h : test b 0 e with
    | true => exact monotone e b 0 n (Nat.zero_le _) h
    | false =>
      cases j : test b n e with
      | false => rfl
      | true => exact False.elim (no ⟨b,0,n,Nat.zero_le _,le,h,j⟩)
  · rintro flat ⟨b,m,n,u,v,f,t⟩
    rw [flat b m u] at f
    rw [flat b n v,f] at t
    contradiction

theorem independent_iff (a z : Bond) (c : Clauses) :
    ¬ Dependence .influence a z c ↔ Constant z c.onLeft ∧ Constant a c.onRight := by
  rw [Dependence,not_or,constant_iff,constant_iff]

theorem threshold (r : Reading) (a z : Bond) (k n : Nat) :
    effect r a z (.receive k n) = true ↔
    Opposite a z ∧ a.key = k ∧ 0 < n ∧ n ≤ a.units := by
  have u : Reacts r a (.receive k n) ↔ 0 < n ∧ n ≤ a.units := by
    cases r with
    | influence =>
      simp only [Reacts,test,decide_eq_true_eq,decide_eq_false_iff_not]
      constructor
      · rintro ⟨_,m,l,_,j,f,t⟩; omega
      · intro h; exact ⟨false,0,n,Nat.zero_le _,h.2,by omega,Nat.le_refl _⟩
    | required =>
      simp only [Reacts,Reachable,test,decide_eq_true_eq]
      constructor
      · rintro ⟨f,_,m,j,t⟩
        exact ⟨f false n (Nat.le_trans t j) (Nat.le_refl _),Nat.le_trans t j⟩
      · intro h
        exact ⟨fun _ _ _ le => Nat.lt_of_lt_of_le h.1 le, false,n,h.2,Nat.le_refl _⟩
  simp only [effect_iff,u,fits,beq_iff_eq]



theorem changedEnds (r : Reading) (a z : Bond) (x y : Term)
    (addr : fits a.key y = true) (old : effect r a z x = true)
    (new : effect r a z y = false) : Character.Different a x y := by
  cases r
  · exact Character.ends a z x y addr old new
  · exact Character.strictEnds a z x y addr old new

theorem witness (r : Reading) (a z : Bond) (x y : Clauses)
    (addr : Known a z y) (old : linked r a z x = true)
    (new : linked r a z y = false) :
    Character.Different z x.onLeft y.onLeft ∨ Character.Different a x.onRight y.onRight := by
  simp only [linked,Bool.or_eq_true,Bool.or_eq_false_iff] at old new
  exact old.elim
    (fun h => .inl (changedEnds r z a _ _ addr.1.1 h new.1))
    (fun h => .inr (changedEnds r a z _ _ addr.2.1 h new.2))

end Dogma.SwapKinds
