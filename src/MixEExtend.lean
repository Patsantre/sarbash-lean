import MixEResource
set_option autoImplicit false
namespace Mixed.E
open Life Life.Model Life.Ledger



structure Next (p : Rules) (a : Allows) (b : Book) (π : Plan) (e : Event) (f : Flow) : Prop where
  pays : ∀ i q d s, f = .reimbursement i q d s → π i q.pool = some q
  issue : ∀ k q, π e.id k = some q → Candidate p a (b.post e f) e.id k q
  total : ∀ k q, Candidate p a (b.post e f) e.id k q → ∃ r, π e.id k = some r

theorem extend_iff {p : Rules} {a : Allows} {b : Book} {e : Event} {f : Flow}
    {π : Plan} (st : State p b) (sv : State p (b.post e f)) (v : Consistent p a b π) :
    Consistent p a (b.post e f) π ↔ Next p a b π e f := by
  have last : (b.post e f).lookup e.id = some ⟨e,b.remaining,f⟩ :=
    (uniqueLine sv.sound.once (l := ⟨e,b.remaining,f⟩)
      (List.mem_append_of_mem_right _ (List.mem_cons_self ..))).1
  constructor
  · intro w
    refine ⟨?_,fun k q => w.basis _ k q _ last,w.complete e.id⟩
    intro i q d s flow
    exact w.paid i q ⟨_,(Compare.D.findSource last).1,d,s,flow⟩
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro i q ⟨l,mem,d,s,flow⟩
      rcases mem_last mem with old|rfl
      · exact v.paid i q ⟨l,old,d,s,flow⟩
      exact h.pays i q d s flow
    · intro i k q l hit pick
      obtain ⟨mem,rfl⟩ := Compare.D.findSource hit
      rcases mem_last mem with old|rfl
      · obtain ⟨pool,ok,y,d,m,src⟩ := v.basis _ _ _ _ (uniqueLine st.sound.once old).1 pick
        exact ⟨pool,ok,y,d,m,source_up (post_extends ..) st.sound.once sv.sound.once src⟩
      exact h.issue _ _ pick
    · intro i k q can
      obtain ⟨pool,ok,y,d,m,src⟩ := can
      obtain ⟨l,hit,bg,ex⟩ := src
      have src : Source p (b.post e f) i q y d m := ⟨l,hit,bg,ex⟩
      obtain ⟨mem,eq⟩ := Compare.D.findSource hit
      rcases mem_last mem with old|new
      · subst i
        have s := (sameSource (post_extends ..) st.sound.once sv.sound.once
          (uniqueLine st.sound.once old).1).mpr src
        exact v.complete _ _ q ⟨pool,ok,y,d,m,s⟩
      rw [new] at eq
      change e.id = i at eq
      subst i
      exact h.total _ q ⟨pool,ok,y,d,m,src⟩

theorem initial_plan (t : Terms) (p : Rules) (a : Allows) (π : Plan) :
    Consistent p a (.initial t) π := by
  refine ⟨?_,?_,?_⟩
  · rintro i q ⟨l,m,_⟩; contradiction
  · intro i k q l hit; cases hit
  · rintro i k q ⟨_,_,_,_,_,_,hit,_⟩; cases hit

theorem internal_next {p : Rules} {b : Book} {a : Allows} {π : Plan}
    {e : Event} {i : EventId} {q : Path} {d : Nat}
    (one : Once (b.post e (repay i q d))) :
    Next p a b π e (repay i q d) ↔
    π i q.pool = some q ∧ ∀ k, π e.id k = none := by
  have no (k : Pool) (r : Path) : ¬ Candidate p a (b.post e (repay i q d)) e.id k r := by
    rintro ⟨_,_,_,_,_,l,hit,_,_,pos,_⟩
    have same : (b.post e (repay i q d)).lookup e.id = some ⟨e,b.remaining,repay i q d⟩ :=
      (uniqueLine one (l := ⟨e,b.remaining,repay i q d⟩)
        (List.mem_append_of_mem_right _ (List.mem_cons_self ..))).1
    cases Option.some.inj (hit.symm.trans same)
    cases rk : r.pool <;> simp [rk,value,repay,Line.excess,Line.credited,Line.received,Line.cash,Line.offset] at pos
  constructor
  · intro h
    refine ⟨h.pays _ _ _ _ rfl,?_⟩
    intro k
    cases pick : π e.id k with
    | none => rfl
    | some r => exact False.elim (no _ _ (h.issue _ _ pick))
  · rintro ⟨picked,omit⟩
    refine ⟨?_,?_,fun k r hr => False.elim (no k r hr)⟩
    · intro j r x s eq
      cases eq
      exact picked
    · intro k r sel
      rw [omit] at sel; contradiction



theorem internal_resources {t : Terms} {p : Rules} {a : Allows} {π : Plan} {b : Book}
    {e : Event} {i : EventId} {q : Path} {d y n m : Nat}
    (st : State p b) (terms : b.terms = t) (eligible : NoK t e)
    (ready : gate b e = none) (pm : Permit p b e i q d y n m)
    (valid : Consistent p a b π) (picked : π i q.pool = some q)
    (omit : ∀ k, π e.id k = none) :
    ∃ v, step t (qualify p) b e = .ok v ∧ State p v ∧ Change p b v e i q d y n m ∧
      Consistent p a v π ∧ Resources p v π := by
  subst t
  have h := post_internal st.sound ready pm
  have sv := step_state st rfl eligible h
  have next := (extend_iff st sv valid).mpr
    ((internal_next sv.sound.once).mpr ⟨picked,omit⟩)
  exact ⟨_,h,sv,change_of_permit st.sound ready pm,next,resources sv next⟩

end Mixed.E
