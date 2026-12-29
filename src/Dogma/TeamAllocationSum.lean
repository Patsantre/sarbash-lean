import Dogma.TeamAllocation


set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Allocation

theorem subtotals (xs ys : List Part) (h : EventKeys.Unique (xs.map Part.who))
    (k : ∀ y ∈ ys, y.who ∈ xs.map Part.who) :
    sum (fun z => towards z.who ys) xs=sum Part.face ys := by
  induction ys with
  | nil =>
    simp only [towards,sum]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h with
      | add _ tail => simp only [sum,Nat.zero_add]; exact ih tail (by simp)
  | cons y ys ih =>
    have yes := k y (by simp)
    have rest := ih (fun z g => k z (List.mem_cons_of_mem _ g))
    simp only [towards,sum] at *
    rw [distribute,indicator _ _ _ h,if_pos yes,rest]

theorem receiptsEqual (v r b es)
    (h : EventKeys.Unique (v.parts.map Part.who))
    (k : ∀ e ∈ es, Correct v r b e) :
    sum (fun z => paidOn b z.who es) v.parts =
      total (fun _ => true) es := by
  induction es with
  | nil =>
    suffices z : ∀ xs, sum (fun _ => 0) xs=0 from z _
    intro xs;induction xs <;> simp_all [sum]
  | cons e es ih =>
    simp only [List.forall_mem_cons] at k
    have loc (y) (m : y ∈ rows b e) : y.who ∈ v.parts.map Part.who := by
      obtain ⟨_,x,w,a,_⟩ := k.1.2.2.2 y m
      exact List.mem_map.mpr ⟨x,w,a⟩
    simp only [paidOn,total,if_true]
    rw [distribute,subtotals _ _ h loc,k.1.2.2.1,ih k.2]

theorem reconcile {v s u t ask ts force b n} (h : run v s u t ask ts force b=some n) :
    sum (fun z => amount b ts t z.who) v.parts = total (fun _ => true) (receipts ts t) := by
  obtain ⟨r,a,⟨_,_,k⟩,_⟩ := (result ..).mp h
  obtain ⟨m,_,_,g,_⟩ := (united_iff ..).mp a.1
  refine receiptsEqual _ _ _ _ ?_ k
  rw [m]
  have good := g.2.1
  cases good with
  | add _ tail => cases tail;assumption

theorem conserved {v s u t ask ts force b n} (h : run v s u t ask ts force b=some n) :
    n + total (fun _ => true) (receipts ts t) ≤ v.header.debt.units ∧
    ∀ z ∈ v.parts, amount b ts t z.who ≤ z.face := by
  obtain ⟨r,a,_,j⟩ := (result ..).mp h
  rw [←reconcile h]
  exact ⟨limit ((available_iff ..).mpr ⟨r,a,j⟩),a.2.2.2.2⟩

theorem fully {v s u t ask ts force b n} (h : run v s u t ask ts force b=some n)
    (all : read v=some .all ∨ v.header.debt.debtor ∈ ask) :
    n + total (fun _ => true) (receipts ts t) = v.header.debt.units := by
  rw [←reconcile h]
  obtain ⟨r,a,_,rfl⟩ := (result ..).mp h
  have c : r=.all ∧ ask≠[] ∨ v.header.debt.debtor ∈ ask :=
    all.imp_left fun x => ⟨Option.some.inj (a.2.1.symm.trans x),a.2.2.1⟩
  rw [full _ _ _ _ _ c,←distribute,←((united_iff ..).mp a.1).2.2.1]
  suffices step : ∀ xs : List Part, (∀ z ∈ xs, amount b ts t z.who ≤ z.face) →
      sum (fun z => z.face-amount b ts t z.who+amount b ts t z.who) xs =
      sum Part.face xs from step _ a.2.2.2.2
  intro xs w
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.forall_mem_cons] at w
    rw [sum,sum,ih w.2,Nat.sub_add_cancel w.1]

end Dogma.Personal.Team.Book.Account.Allocation
