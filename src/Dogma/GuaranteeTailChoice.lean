import Dogma.GuaranteeTailPrice
set_option autoImplicit false
namespace Dogma.Guarantee.Settlement.Tail

def missed (f : Feed) (d : Nat) : Price → List Key
  | .fixed _ => []
  | .observed i => if (f i d).isSome then [] else [i]
  | .add x y | .subtract x y => missed f d x ++ missed f d y
  | .atMost _ x => missed f d x
  | .fromDay t u v => if d<t then missed f d u else missed f d v

private theorem append (i : Key) (a b : List Key) : i ∈ a++b ↔ i ∈ a ∨ i ∈ b := by
  induction a with
  | nil => simp
  | cons x l ih => simp [List.mem_cons,ih,or_assoc]

theorem cites_iff (f d q i) : i ∈ missed f d q ↔ Cites d i q ∧ f i d=none := by
  induction q with
  | fixed _ => simp [missed,Cites]
  | observed j =>
      by_cases h : i=j
      · subst i
        cases h : f j d <;> simp [missed,Cites,h]
      · cases z : f j d <;> simp [missed,Cites,z,h]
  | add u v a b | subtract u v a b =>
      simp only [missed,append,a,b,Cites]
      exact ⟨fun h => h.elim (fun ⟨c,t⟩ => ⟨.inl c,t⟩) (fun ⟨c,t⟩ => ⟨.inr c,t⟩),
        fun ⟨m,p⟩ => m.elim (fun h => .inl ⟨h,p⟩) (fun h => .inr ⟨h,p⟩)⟩
  | atMost _ _ a => exact a
  | fromDay t u v a b =>
      by_cases z : d<t
      · simp [missed,z,a,Cites,Nat.not_le_of_gt z]
      · simp [missed,z,b,Cites,Nat.le_of_not_lt z]

def choose (f d q) :=
  match missed f d q with
  | [] => 0
  | k::_ => k

theorem selected (f d q) :
    accepts f d (choose f d q) q=true ↔ ∃ k, One f d k q := by
  rw [domain]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨k,u⟩ x c g
    have i := (cites_iff ..).mpr ⟨c,g⟩
    unfold choose
    cases t : missed f d q with
    | nil => rw [t] at i; contradiction
    | cons b l =>
      have mem : b ∈ missed f d q := by rw [t]; exact List.mem_cons_self ..
      obtain ⟨j,y⟩ := (cites_iff ..).mp mem
      exact (u x c g).trans (u b j y).symm


def range (f d q ks m) :=
  (∃ n, Calculates f d q n) ∨ (∃ k, One f d k q) ∨ Samples.covered f d ks m q=true

def compute (f d q ks m) :=
  match resolve f d q with
  | some n => Samples.Answer.unique n
  | none => if accepts f d (choose f d q) q then answer f d (choose f d q) q
            else Samples.answer f d ks m q

theorem computes (f d q ks m n) :
    compute f d q ks m=.unique n ↔ range f d q ks m ∧ Determined f d q n := by
  unfold range compute
  cases u : resolve f d q with
  | some z =>
    have p : Determined f d q z := sound u
    have i : ∃ n, Calculates f d q n := ⟨z,(calculates ..).mp u⟩
    constructor
    · intro e
      cases e
      exact ⟨.inl i,p⟩
    · rintro ⟨_,b⟩
      exact congrArg Samples.Answer.unique ((p (fun _ => 0)).symm.trans (b _))
  | none =>
    have r : ¬∃ n, Calculates f d q n := by
      rintro ⟨n,h⟩
      have k := (calculates ..).mpr h
      rw [u] at k
      contradiction
    simp only [r,false_or,←selected]
    split
    · rename_i e
      rw [price,←domain]
      simp [e]
    · rename_i e
      simp [Samples.unique_iff,e]

theorem supports (f d q ks m) :
    compute f d q ks m=.outside ↔ ¬ range f d q ks m := by
  unfold range compute
  simp only [←calculates,←selected]
  cases resolve f d q with
  | some _ => simp
  | none =>
    cases v : accepts f d (choose f d q) q
    · simp [Samples.answer]
      cases Samples.covered f d ks m q <;> simp
      split <;> simp
    · simp [answer,v]
      cases counter f d q <;> simp

theorem variation (f d q ks m) :
    compute f d q ks m=.different ↔ range f d q ks m ∧
      ∃ u w, amount (fill f u d) d q ≠ amount (fill f w d) d q := by
  rw [←undecided_iff]
  constructor
  · intro h
    refine ⟨Classical.byContradiction fun p => ?_,?_⟩
    · have z := (supports ..).mpr p
      rw [h] at z
      contradiction
    · rintro ⟨n,t⟩
      have ok : range f d q ks m := by
        apply Classical.byContradiction
        intro p
        have z := (supports ..).mpr p
        rw [h] at z
        contradiction
      have e := (computes ..).mpr ⟨ok,t⟩
      rw [h] at e
      contradiction
  · rintro ⟨ok,no⟩
    cases e : compute f d q ks m with
    | outside => exact ((supports ..).mp e ok).elim
    | unique n => exact (no ⟨n,((computes ..).mp e).2⟩).elim
    | different => rfl
end Dogma.Guarantee.Settlement.Tail
