import Dogma.BatchValue



set_option autoImplicit false
namespace Dogma.Exchange.Batch.Equivalent

private theorem separate (x : Key) (xs ys : List Key) (m : x ∈ xs ++ ys) :
    x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact Or.inr m
  | cons a xs ih =>
    rw [List.cons_append,List.mem_cons] at m
    rcases m with h|h
    · exact Or.inl (List.mem_cons.mpr (Or.inl h))
    · rcases ih h with k|k
      · exact Or.inl (List.mem_cons_of_mem _ k)
      · exact Or.inr k

theorem addKeys {xs : Entries} (a : Trace.Admissible xs) (ys : List Key)
    (ok : EventKeys.Unique ys) (d : ∀ x ∈ xs, x.uid ∉ ys) :
    EventKeys.Unique (xs.map Item.uid ++ ys) := by
  induction a with
  | nil => exact ok
  | cons x xs _ sep ih =>
    apply EventKeys.Unique.add
    · intro u
      rcases separate _ (xs.map Item.uid) ys u with left | right
      · obtain ⟨y,mem,same⟩ := List.mem_map.mp left
        exact (sep y mem).1 same.symm
      · exact d x (by simp) right
    · exact ih (fun y h => d y (by simp [h]))

theorem clean (o xs z t h k) (q : totals o xs t=some z)
    (given : reserved o xs t .seller h=some k) :
    EventKeys.Unique (trialKeys xs {} h t) := by
  have a := ((totals_iff ..).mp q).1.2.1
  have b := addKeys a [] .nil (by simp)
  simp only [List.append_nil] at b
  cases h with
  | none => simpa [trialKeys,EventKeys.opt,Option.filter] using b
  | some e =>
    cases clock : e.delivery.time.through t with
    | false => simpa [trialKeys,EventKeys.opt,Option.filter,clock] using b
    | true =>
      have unique := ((reserved_iff _ _ _ _ _ _ clock).mp given).1
      simp only [distinctNotice,List.all_eq_true,Bool.and_eq_true,bne_iff_ne] at unique
      have ends : EventKeys.Unique [e.delivery.uid] := .add (by simp) .nil
      have c := addKeys a [e.delivery.uid] ends (by
        intro x m
        simp [(unique x m).1.symm])
      simpa [trialKeys,EventKeys.opt,Option.filter,clock] using c

theorem ordinary (o xs z t n h k) (q : totals o xs t=some z)
    (a : active o z t) (d : o.rules={}) (given : reserved o xs t .seller h=some k) :
    sue .accepted o {} xs t {} (priceClaim o n) h=some .pass ↔
      0<n ∧ n ≤ acceptedValue o z - z.paid := by
  rw [exactPrice _ _ _ _ _ _ _ q a d given,and_iff_right (clean _ _ _ _ _ _ q given)]

theorem whole (o xs z t n) (q : totals o xs t=some z)
    (div : divisible o=true) (seq : o.sequence=.afterAll) :
    sue .accepted o {} xs t {} (priceClaim o n) none=some .pass ↔
      0<n ∧ o.due.earlier t=true ∧ z.taken=o.lot.units ∧ n ≤ o.cash.units - z.paid := by
  rw [seller _ _ _ _ _ q div,and_iff_right (clean o xs z t none 0 q rfl),ready_iff]
  by_cases full : z.taken=o.lot.units
  · have e := (parts _ _ _ _ q).1
    simp [deficiency,full] at e
    simp [seq,full,e]
  · simp [seq,full]

theorem short (o xs z t v r) (q : totals o xs t=some z)
    (div : divisible o=true) (seq : o.sequence=.afterAll) (a : z.taken≠o.lot.units) :
    view v r o xs t = some (.deferred (openPrice o z)) := by
  simp [view,q,deferred_iff,div,mature,seq,a]

end Dogma.Exchange.Batch.Equivalent
