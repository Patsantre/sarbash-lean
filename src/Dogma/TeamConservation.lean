import Dogma.TeamCash



set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account

theorem distribute (f g : Part → Nat) (xs : List Part) :
    sum (fun z => f z+g z) xs=sum f xs+sum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sum,ih];omega

theorem indicator (xs : List Part) (i q : Nat) (h : EventKeys.Unique (xs.map Part.who)) :
    sum (fun z => if i==z.who then q else 0) xs=
      (if i ∈ xs.map Part.who then q else 0) := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    cases h with
    | add one tail =>
      rw [sum,ih tail]
      simp only [List.map,List.mem_cons,beq_iff_eq]
      by_cases e : i=x.who
      · simp [e,one]
      · simp [e]

theorem allPaid (xs : List Part) (ys : List Line)
    (h : EventKeys.Unique (xs.map Part.who))
    (k : ∀ e ∈ ys, e.what.part ∈ xs.map Part.who) :
    sum (fun z => total (fun e => e.what.part==z.who) ys) xs =
    total (fun _ => true) ys := by
  induction ys with
  | nil => induction xs with
    | nil => rfl
    | cons z zs ih =>
      cases h with
      | add _ h => simp only [sum,total,Nat.zero_add];exact ih h (by simp)
  | cons y ys ih =>
    have u := k y (by simp)
    have w := ih (fun e he => k e (List.mem_cons_of_mem _ he))
    simp only [total] at *
    rw [distribute,indicator _ _ _ h,w,if_pos u]
    rfl

theorem reconcile {v s u t ask ts n} (h : run v s u t ask ts=some n) :
    sum (fun z => paid ts t z.who) v.parts = total (fun _ => true) (receipts ts t) := by
  obtain ⟨r,a,f,_⟩ := (result ..).mp h
  obtain ⟨m,_,_,g,_⟩ := (united_iff ..).mp a.1
  apply allPaid
  · rw [m]
    have good := g.2.1
    cases good with
    | add _ tail => cases tail;assumption
  · intro e he
    obtain ⟨h,k⟩ := List.mem_filter.mp he
    obtain ⟨j,l⟩ := List.mem_filter.mp h
    obtain ⟨_,_,_,_,_,_,_,z,w,g,_⟩ := f.2.2.2.2 e j l k
    exact List.mem_map.mpr ⟨z,w,g⟩

theorem conserved {v s u t ask ts n} (h : run v s u t ask ts=some n) :
    n + total (fun _ => true) (receipts ts t) ≤ v.header.debt.units := by
  rw [←reconcile h];exact (pieces h).1

theorem fully {v s u t ask ts n} (h : run v s u t ask ts=some n)
    (all : read v=some .all ∨ v.header.debt.debtor ∈ ask) :
    n + total (fun _ => true) (receipts ts t) = v.header.debt.units := by
  have p := (pieces h).2
  rw [←reconcile h]
  obtain ⟨r,a,_,rfl⟩ := (result ..).mp h
  have c : r=.all ∧ ask≠[] ∨ v.header.debt.debtor ∈ ask :=
    all.imp_left fun x => ⟨Option.some.inj (a.2.1.symm.trans x),a.2.2.1⟩
  rw [full _ _ _ _ _ c,←distribute,←((united_iff ..).mp a.1).2.2.1]
  suffices step : ∀ xs : List Part, (∀ z ∈ xs, paid ts t z.who ≤ z.face) →
      sum (fun z => z.face-paid ts t z.who+paid ts t z.who) xs = sum Part.face xs from step _ p
  intro xs b
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.forall_mem_cons] at b
    rw [sum,sum,ih b.2,Nat.sub_add_cancel b.1]

end Dogma.Personal.Team.Book.Account
