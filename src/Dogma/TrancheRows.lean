import Dogma.TrancheBounds
set_option autoImplicit false
namespace Dogma.Repeat.Slice



structure Row where
  source : Nat
  cash : Bool
  paid : Nat
  deriving Repr, DecidableEq

def sum (kind : Bool) : List Row → Nat
  | [] => 0
  | r::rs => (if r.cash=kind then r.paid else 0)+sum kind rs

def totals (c last : Nat) (rs : List Row) : Totals :=
  ⟨c,sum true rs,last,sum false rs⟩



abbrev Portion := Nat × Nat

inductive Split : List Row → List Portion → Nat → Nat → Prop where
  | empty : Split [] [] 0 0
  | cash {id p q rs xs a o} (le : q≤p) (tail : Split rs xs a o) :
    Split (⟨id,true,p⟩::rs) ((q,id)::xs) (q+a) o
  | net {id p q rs xs a o} (le : q≤p) (tail : Split rs xs a o) :
    Split (⟨id,false,p⟩::rs) ((q,id)::xs) a (q+o)

theorem sums {rs xs a o} (h : Split rs xs a o) :
    a≤sum true rs ∧ o≤sum false rs ∧ xs.map Prod.snd=rs.map Row.source := by
  induction h with
  | empty => exact ⟨Nat.le_refl _,Nat.le_refl _,rfl⟩
  | cash le _ ih => simp [sum,ih.2.2];omega
  | net le _ ih => simp [sum,ih.2.2];omega

def fill : List Row → Nat → Nat → List Portion
  | [],_,_ => []
  | r::rs,a,o =>
    if r.cash then (min a r.paid,r.source)::fill rs (a-r.paid) o
    else (min o r.paid,r.source)::fill rs a (o-r.paid)

theorem makes (rs a o) (p : a≤sum true rs) (n : o≤sum false rs) :
    Split rs (fill rs a o) a o := by
  induction rs generalizing a o with
  | nil =>
    have x : a=0 := Nat.eq_zero_of_le_zero p
    have y : o=0 := Nat.eq_zero_of_le_zero n
    subst a;subst o; exact .empty
  | cons r rs ih =>
    obtain ⟨id,flag,paid⟩ := r
    cases flag
    · simp [sum] at p n
      have k := Split.net (id:=id) (Nat.min_le_right o paid) (ih a (o-paid) p (by omega))
      rw [show min o paid+(o-paid)=o by omega] at k
      exact k
    · simp [sum] at p n
      have k := Split.cash (id:=id) (Nat.min_le_right a paid) (ih (a-paid) o (by omega) n)
      rw [show min a paid+(a-paid)=a by omega] at k
      exact k

theorem attainable (rs a o) :
    (∃ xs, Split rs xs a o) ↔ a≤sum true rs ∧ o≤sum false rs := by
  constructor
  · rintro ⟨_,h⟩;exact ⟨(sums h).1,(sums h).2.1⟩
  · rintro ⟨p,q⟩; exact ⟨_,makes _ _ _ p q⟩

def Allocation (c last : Nat) (rs : List Row) (s k : Nat) (xs : List Portion) :=
  ∃ a o, Split rs xs a o ∧ k>0 ∧ k≤last ∧ a+k=s ∧ s+o=c

theorem rows_iff (c last rs s k) :
    (∃ xs, Allocation c last rs s k xs) ↔ Assigned (totals c last rs) s k := by
  constructor
  · rintro ⟨xs,a,o,h,e⟩
    exact ⟨a,o,(sums h).1,(sums h).2.1,e⟩
  · rintro ⟨a,o,p,n,e⟩
    exact ⟨_,a,o,makes rs a o p n,e⟩

theorem sample (c last rs s k) (ok : Assigned (totals c last rs) s k) :
    Allocation c last rs s k (fill rs (s-k) (c-s)) := by
  obtain ⟨a,o,p,n,x,y,j,t⟩ := ok
  change s+o=c at t
  rw [show s-k=a by omega,show c-s=o by omega]
  exact ⟨a,o,makes rs a o p n,x,y,j,t⟩
end Dogma.Repeat.Slice
