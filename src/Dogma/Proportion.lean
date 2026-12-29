import Dogma.Designation



set_option autoImplicit false
namespace Dogma.Destination
structure Share where
  entry : Entry
  received : Nat
  deriving Repr, DecidableEq

def spent : List Share → Nat
  | [] => 0
  | a::as => a.received + spent as

def portion (p total : Nat) : List Entry → Option (List Share)
  | [] => some []
  | e::es =>
    if (p*e.bond.units)%total = 0 then
      (portion p total es).map (fun xs => ⟨e,p*e.bond.units/total⟩::xs)
    else none

inductive Proportional (p total : Nat) : List Entry → List Share → Prop
  | nil : Proportional p total [] []
  | cons {e : Entry} {es : List Entry} {n : Nat} {xs : List Share}
      (exactAmount : n * total = p * e.bond.units)
      (rest : Proportional p total es xs) :
      Proportional p total (e::es) (⟨e,n⟩::xs)

theorem portion_iff (p t : Nat) (es : List Entry) (xs : List Share) (ht : 0 < t) :
    portion p t es = some xs ↔ Proportional p t es xs := by
  induction es generalizing xs with
  | nil =>
    constructor
    · intro h; cases Option.some.inj h; exact .nil
    · intro h; cases h; rfl
  | cons a es ih =>
    rw [portion]
    constructor
    · intro h
      split at h
      · next g =>
        cases u : portion p t es with
        | none => simp [u] at h
        | some z =>
          simp only [u,Option.map,Option.some.injEq] at h
          subst xs
          exact .cons (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero g)) ((ih z).mp u)
      · cases h
    · intro h
      cases h with
      | @cons _ _ n ys hn hy =>
        have a1 : (p*a.bond.units)%t = 0 := Nat.mod_eq_zero_of_dvd ⟨n,by
          rw [← hn,Nat.mul_comm]⟩
        have a2 := Nat.div_eq_of_eq_mul_left ht hn.symm
        simp [a1,a2,(ih ys).mpr hy]

theorem Proportional.volume {p t : Nat} {es : List Entry} {xs : List Share}
    (h : Proportional p t es xs) : spent xs * t = p * principal es := by
  induction h with
  | nil => simp [spent,principal]
  | cons u _ ih => simp only [spent,principal,Nat.add_mul,Nat.mul_add,u,ih]

theorem Proportional.aligned {p t : Nat} {es : List Entry} {xs : List Share}
    (h : Proportional p t es xs) : xs.map Share.entry = es := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Proportional.row {p t : Nat} {es : List Entry} {xs : List Share}
    (h : Proportional p t es xs) {a : Share} (u : a ∈ xs) :
    a.entry ∈ es ∧ a.received * t = p * a.entry.bond.units := by
  induction h with
  | nil => cases u
  | cons v _ ih =>
    rcases List.mem_cons.mp u with rfl|g
    · exact ⟨List.mem_cons_self _ _,v⟩
    · exact ⟨List.mem_cons_of_mem _ (ih g).1,(ih g).2⟩

def divide (p : Nat) (es : List Entry) :=
  if 0 < principal es ∧ p ≤ principal es then portion p (principal es) es else none

def Proper (p : Nat) (es : List Entry) (xs : List Share) :=
  0 < principal es ∧ p ≤ principal es ∧ Proportional p (principal es) es xs

theorem divide_iff (p : Nat) (es : List Entry) (xs : List Share) :
    divide p es = some xs ↔ Proper p es xs := by
  unfold divide Proper
  split
  · next h => simp [portion_iff _ _ _ _ h.1,h]
  · next h => exact
      ⟨(fun g => by cases g),fun g => False.elim (h ⟨g.1,g.2.1⟩)⟩

theorem full_cost (p : Nat) (es : List Entry) (xs : List Share)
    (h : divide p es = some xs) :
    spent xs = p ∧ xs.map Share.entry = es ∧ ∀ a ∈ xs, a.received ≤ a.entry.bond.units := by
  obtain ⟨u,v,g⟩ := (divide_iff _ _ _).mp h
  refine ⟨Nat.eq_of_mul_eq_mul_right u g.volume,g.aligned,?_⟩
  intro a ha
  have e := (g.row ha).2
  have b := Nat.mul_le_mul_right a.entry.bond.units v
  rw [Nat.mul_comm (principal es)] at b
  exact Nat.le_of_not_lt fun l => Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right l u)
    (by rw [e]; exact b)

theorem indivisible (p : Nat) (es : List Entry) (a : Entry)
    (u : a ∈ es) (bad : (p*a.bond.units)%principal es ≠ 0) :
    divide p es = none := by
  cases g : divide p es with
  | none => rfl
  | some xs =>
    have q := ((divide_iff _ _ _).mp g).2.2
    rw [← q.aligned,List.mem_map] at u
    obtain ⟨x,h,rfl⟩ := u
    exact False.elim (bad (Nat.mod_eq_zero_of_dvd ⟨x.received,
      (q.row h).2.symm.trans (Nat.mul_comm _ _)⟩))

end Dogma.Destination
