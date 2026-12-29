import FixReturnReceipts
set_option autoImplicit false
namespace Revision.DerivedReturn
open Life Life.Ledger Mixed

variable {i : Input} {a : Answer} {j : EventId} {e : Event} {es : List Event}
  {g : Ground} {t : Terms} {p : Model.Rules}

theorem last_mem (h : es.getLast? = some e) : e ∈ es := by
  induction es with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => change some x = some e at h; cases h; exact List.mem_cons_self ..
    | cons y ys => exact List.mem_cons_of_mem _ (ih h)

theorem filter_commute (f k : Event → Bool) (es : List Event) :
    (es.filter f).filter k = (es.filter k).filter f := by
  induction es with
  | nil => rfl
  | cons e es ih => cases a : f e <;> cases b : k e <;> simp [a,b,ih]

theorem payments_filter (p : Model.Rules) (es : List Event) (j : EventId)
    (q : Path) (f : Event → Bool) :
    payments p (es.filter f) j q = (payments p es j q).filter f := by
  rw [payments,payments,filter_commute f (separate _),filter_commute f (linked _ _ _)]

theorem filter_bound (f : Event → Bool) (es : List Event) :
    received (es.filter f) ≤ received es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons,received]
    split
    · exact Nat.add_le_add_left ih _
    · exact Nat.le_trans ih (Nat.le_add_left ..)

theorem filter_full (f : Event → Bool) (es : List Event)
    (pos : ∀ e ∈ es, 0 < amount e)
    (full : received (es.filter f) = received es) : es.filter f = es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,received] at full
    rw [List.filter_cons]
    split at full
    next yes =>
      rw [if_pos yes]
      exact congrArg _ (ih (fun e m => pos e (.tail _ m)) (Nat.add_left_cancel full))
    next no =>
      have lt := Nat.lt_of_le_of_lt (filter_bound f xs)
        (Nat.lt_add_of_pos_left (n := received xs) (pos x (.head _)))
      exact False.elim (Nat.ne_of_lt lt full)

private theorem contains_of_mem {j : EventId} {ids : List EventId} (h : j ∈ ids) :
    ids.contains j = true := by
  induction ids with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · simp [List.contains,List.elem]
    · have old := ih m
      simp [List.contains,List.elem] at old ⊢
      split <;> simp [old]

private theorem distinct_ids {ids : List EventId} (h : duplicate ids es = none) :
    (∀ e ∈ es, e.id ∉ ids) ∧ (∀ e ∈ es, es.filter (fun u => u.id == e.id) = [e]) := by
  induction es generalizing ids with
  | nil => simp
  | cons x xs ih =>
    rw [duplicate] at h
    split at h
    · contradiction
    next fresh =>
      obtain ⟨away,alone⟩ := ih h
      have diff : ∀ e ∈ xs, e.id ≠ x.id :=
        fun e m eq => away e m (List.mem_cons.mpr (.inl eq))
      constructor
      · intro e m old
        rcases List.mem_cons.mp m with rfl|mem
        · exact fresh (contains_of_mem old)
        · exact away _ mem (.tail _ old)
      · intro e m
        rcases List.mem_cons.mp m with rfl|mem
        · simp only [List.filter_cons,beq_self_eq_true,↓reduceIte]
          rw [List.filter_eq_nil.mpr (by simpa using diff)]
        · simp [Ne.symm (diff e mem),alone e mem]


theorem unique_source (h : Revision.evaluate i = .ok a) {j : EventId} {q : Path}
    (m : e ∈ payments i.story.rules a.events j q) {s : Event} (src : s ∈ a.events) :
    a.events.filter (fun u => u.id == s.id) = [s] := by
  obtain ⟨inA,sep⟩ := List.mem_filter.mp (List.mem_filter.mp m).1
  have vis := (accepted h).2.2.2.1
  rw [vis] at inA src ⊢
  have has : i.story.raw.events.any (separate i.story.rules) = true :=
    List.any_eq_true.mpr ⟨_,(List.mem_filter.mp inA).1,sep⟩
  have check : validate i = none := by
    unfold Revision.evaluate at h
    split at h
    · contradiction
    · assumption
  simp only [validate,has,↓reduceIte] at check
  split at check
  · contradiction
  next good =>
    obtain ⟨outside,here⟩ := List.mem_filter.mp src
    rw [visible,filter_commute, (distinct_ids good).2 s outside]
    simp [here]

structure Founded (t : Terms) (p : Model.Rules) (es : List Event)
    (j : EventId) (g : Ground) : Prop where
  source : es.filter (fun u => u.id == j) = [g.expense]
  fact : g.expense.fact = .paid t.surety t.creditor g.debtor g.face
  role : Timeline.debtorRole t g.debtor = true
  positive : 0 < g.face
  rows : g.receipts = payments p es j .repeatRegress
  last : g.receipts.getLast? = some g.closing
  total : received g.receipts = g.face

theorem founded : ground t p es j = .ok g ↔ Founded t p es j g := by
  constructor
  · intro h
    simp only [ground] at h
    repeat' first | contradiction | split at h
    rename_i s hs _ x y w n fact check _ e last sum
    cases Except.ok.inj h
    simp at check
    obtain ⟨rfl,rfl,role,pos⟩ := check
    exact ⟨hs,fact,role,Nat.pos_of_ne_zero pos,rfl,last,sum⟩
  · rintro ⟨src,fact,role,pos,rows,last,sum⟩
    simp only [ground,src,fact,role,← rows,last,sum]
    simp [Nat.ne_of_gt pos]

theorem candidate_facts {l : Line} {c : Claim}
    (h : Revision.evaluate i = .ok a)
    (hit : a.principal.book.lookup j = some l)
    (src : l.event.fact = .paid i.story.raw.terms.surety i.story.raw.terms.creditor
      g.debtor g.face)
    (cand : candidate a.principal j .repeatRegress = .ok c) :
    repeatScope a.principal l = true ∧
      c = ⟨j,.repeatRegress,i.story.raw.terms.surety,g.debtor,l.excess,0⟩ ∧
      capacity a.principal j = l.excess ∧ l.excess ≤ g.face := by
  have st := E.calculated (accepted h).1
  simp only [candidate,hit,beq_self_eq_true,↓reduceIte] at cand
  split at cand
  · rename_i scope
    obtain ⟨u,look,⟨_,_,x,w,attribution,holder,calculation⟩,_,_,id,path,recovered⟩ :=
      (E.ledger_iff st.sound.balance).mp cand
    cases Option.some.inj (look.symm.trans hit)
    simp only [Ledger.attribution,src,Option.some.injEq,Prod.mk.injEq] at attribution
    obtain ⟨rfl,rfl⟩ := attribution
    obtain ⟨_,_,debtor,limit⟩ := calculation
    have own := holder (by decide)
    change c.recovered = a.principal.book.reimbursed j .excess at recovered
    rw [E.unreturned st j] at recovered
    refine ⟨scope,?_,E.exactCost st.sound.once hit .excess,?_⟩
    · cases c; simp_all only
    · have le := (line_bounds l).2.2.2.1
      apply Nat.le_trans le
      cases flow : l.flow <;> simp [Line.cash,Line.amount,src,flow]
  · contradiction

end Revision.DerivedReturn
