import Dogma.EndEvents




set_option autoImplicit false
namespace Dogma.EndScope.Months

structure Row where
  period : Nat
  amount : Nat
  deriving Repr, DecidableEq

def total : List Row → Nat
  | [] => 0
  | x::xs => x.amount + total xs

def valid : List Row → Bool
  | [] => true
  | x::xs => decide (0<x.amount) && xs.all (fun y => decide (x.period<y.period)) && valid xs

def Ordered : List Row → Prop
  | [] => True
  | x::xs => 0<x.amount ∧ (∀ y ∈ xs, x.period<y.period) ∧ Ordered xs

theorem sound (xs) : valid xs=true ↔ Ordered xs := by
  induction xs with
  | nil => simp [valid,Ordered]
  | cons _ _ ih => simp [valid,Ordered,List.all_eq_true,ih,and_assoc]

theorem positive {xs} (h : Ordered xs) : ∀ x ∈ xs, 0<x.amount := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    cases List.mem_cons.mp hx with
    | inl e => subst x; exact h.1
    | inr u => exact ih h.2.2 x u

theorem unique {xs} (h : Ordered xs) (x y : Row) (i : x ∈ xs) (j : y ∈ xs)
    (k : x.period=y.period) : x=y := by
  induction xs with
  | nil => cases i
  | cons z zs ih =>
    rcases List.mem_cons.mp i with rfl|u <;> rcases List.mem_cons.mp j with rfl|v
    · rfl
    · have := h.2.1 y v
      omega
    · have := h.2.1 x u
      omega
    · exact ih h.2.2 u v

def take (xs : List Row) (ids : List Nat) := xs.filter (fun x => decide (x.period ∈ ids))
def leave (xs : List Row) (ids : List Nat) := xs.filter (fun x => !(decide (x.period ∈ ids)))

theorem splitSum (xs ids) : total (take xs ids)+total (leave xs ids)=total xs := by
  unfold take leave
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases k : x.period ∈ ids <;> simp [List.filter,k,total] <;> omega

theorem paidAll (xs ids) (h : Ordered xs) :
    total (leave xs ids)=0 ↔ ∀ x ∈ xs, x.period ∈ ids := by
  induction xs with
  | nil => simp [leave,total]
  | cons x xs ih =>
    have small := ih h.2.2
    have pos := h.1
    by_cases k : x.period ∈ ids
    · simp [leave,List.filter,k] at small ⊢
      exact small
    · simp [leave,List.filter,k,total]; omega

theorem repeatKey (xs i ids) :
    take xs (i::i::ids)=take xs (i::ids) ∧ leave xs (i::i::ids)=leave xs (i::ids) := by
  simp [take,leave,← or_assoc]

structure Finding where
  bond : Bond
  schedule : List Row
  cause : Basis
  happened : Event
  names : List Nat
  deriving Repr, DecidableEq

def ok (r : Reading) (a : Obligation) (xs : List Row) (d : Finding) (e : Event) (cut : Moment) :=
  a.bond==d.bond && d.schedule==xs && d.happened==e &&
  a.bond.debtor != a.bond.creditor && a.bond.conduct==.doAct && Foreign.money a.bond.object &&
  valid xs && total xs==a.bond.units && !d.names.isEmpty &&
  d.names.all (fun n => xs.any fun x => x.period==n) &&
  (a.divisibleAct || decide (total (leave xs d.names)=0)) &&
  fits a d.cause e && source r d.cause.instrument e.method && performed a e cut

def Admissible (r : Reading) (a : Obligation) (xs : List Row) (d : Finding) (e : Event) (cut : Moment) :=
  a.bond=d.bond ∧ d.schedule=xs ∧ d.happened=e ∧
  a.bond.debtor≠a.bond.creditor ∧ a.bond.conduct=.doAct ∧ (∃ k, a.bond.object=.money k) ∧
  Ordered xs ∧ total xs=a.bond.units ∧ d.names≠[] ∧
  (∀ n ∈ d.names, ∃ x ∈ xs, x.period=n) ∧
  (a.divisibleAct=true ∨ total (leave xs d.names)=0) ∧
  Linked a d.cause e ∧ (e.method=.request →
    d.cause.instrument=.code ∨ d.cause.instrument=.statute ∨ d.cause.instrument=.agreement ∨
    (d.cause.instrument=.regulation ∧ r=.referral)) ∧ Occurred a e cut

theorem exactInput (r a xs d e t) : ok r a xs d e t=true ↔ Admissible r a xs d e t := by
  have nil (l : List Nat) : (!l.isEmpty)=true ↔ l≠[] := by cases l <;> simp [List.isEmpty]
  simp only [ok,Admissible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    Foreign.money_iff,sound,decide_eq_true_eq,nil,List.all_eq_true,List.any_eq_true,
    linked_iff,source_iff,performed_iff,and_assoc]

def result (r a xs d e t) :=
  if ok r a xs d e t then some (take xs d.names,leave xs d.names) else none

theorem closed (r a xs d e t y z) : result r a xs d e t=some (y,z) ↔
    Admissible r a xs d e t ∧ take xs d.names=y ∧ leave xs d.names=z := by
  by_cases h : Admissible r a xs d e t <;> simp [result,exactInput,h]

theorem entry {r a xs d e t y z} (h : result r a xs d e t=some (y,z)) (x) :
    (x ∈ y ↔ x ∈ xs ∧ x.period ∈ d.names) ∧
    (x ∈ z ↔ x ∈ xs ∧ x.period ∉ d.names) := by
  obtain ⟨_,rfl,rfl⟩ := (closed ..).mp h
  simp [take,leave,List.mem_filter]

theorem reduced {r a xs d e t y z} (h : result r a xs d e t=some (y,z)) :
    0<total y ∧ total y+total z=a.bond.units ∧
    (total z=0 ↔ ∀ x ∈ xs, x.period ∈ d.names) ∧
    (0<total z → a.divisibleAct=true) := by
  obtain ⟨ok,rfl,rfl⟩ := (closed ..).mp h
  obtain ⟨_,_,_,_,_,_,ord,amount,nz,subset,part,_⟩ := ok
  refine ⟨?_,(splitSum ..).trans amount,paidAll _ _ ord, fun q =>
    part.resolve_right (Nat.ne_of_gt q)⟩
  obtain ⟨n,hn⟩ : ∃ n, n ∈ d.names := by
    cases w : d.names with
    | nil => exact (nz w).elim
    | cons z zs => exact ⟨z,.head _⟩
  obtain ⟨x,i,j⟩ := subset n hn
  have m : x ∈ take xs d.names := by simp [take,List.mem_filter,i,j,hn]
  have bound (ls : List Row) (p : x ∈ ls) : x.amount≤total ls := by
    induction ls with
    | nil => cases p
    | cons z zs ih =>
      rw [total]
      rcases List.mem_cons.mp p with rfl|u
      · omega
      · have := ih u
        omega
  exact Nat.lt_of_lt_of_le (positive ord x i) (bound _ m)

end Dogma.EndScope.Months
