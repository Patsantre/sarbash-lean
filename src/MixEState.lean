import MixETrace
set_option autoImplicit false
namespace Mixed.E
open Life Life.Model Life.Ledger

def NoK (t : Terms) (e : Event) : Prop := ∀ y w n, e.fact ≠ .paid t.creditor y w n



structure State (p : Rules) (b : Book) : Prop where
  sound : Sound b.terms.principal b
  settled : Settled p b
  origin : ∀ l ∈ b.entries, 0 < l.received → Funded p b.terms l
  credit : ∀ i q, Paid b i q → q.pool = .credited
  actual : ∀ l ∈ b.entries, ∀ i q d s, l.flow = .reimbursement i q d s →
    ∃ u y n m, Extends u b ∧ l.prior = u.remaining ∧ l.event.id ∉ u.ids ∧
      Permit p u l.event i q d y n m ∧ s = reason i q ∧
      prior (slice b 0) l.event = priorHistory u.terms u l.event

theorem init (p : Rules) (t : Terms) : State p (.initial t) := by
  refine ⟨initial_sound t,?_,?_,?_,?_⟩
  · rintro i q ⟨l,mem,_⟩; contradiction
  · intro l mem; contradiction
  · rintro i q ⟨l,mem,_⟩; contradiction
  · intro l mem; contradiction

theorem ext_trans {a b c : Book} (ab : Extends a b) (bc : Extends b c) : Extends a c := by
  obtain ⟨t,x,h⟩ := ab
  obtain ⟨s,y,k⟩ := bc
  exact ⟨s.trans t,x++y,by rw [k,h,List.append_assoc]⟩

theorem step_state {t : Terms} {p : Rules} {b v : Book} {e : Event}
    (st : State p b) (terms : b.terms = t) (eligible : NoK t e)
    (h : step t (qualify p) b e = .ok v) : State p v := by
  subst t
  obtain ⟨fresh,f,flow,check,rfl⟩ := step_ok h
  have sv := postSound st.sound fresh check
  refine ⟨sv,keep_settled st.sound sv st.settled flow,?_,?_,?_⟩
  · intro l mem pos
    rcases mem_last mem with old|rfl
    · exact st.origin _ old pos
    exact funded flow pos
  · rintro i q ⟨l,mem,d,s,paid⟩
    rcases mem_last mem with old|rfl
    · exact st.credit i q ⟨l,old,d,s,paid⟩
    change f = _ at paid
    subst f
    exact Compare.D.onlyCredit rfl eligible flow
  · intro l mem i q d s paid
    rcases mem_last mem with old|rfl
    · obtain ⟨u,y,n,m,ext,r⟩ := st.actual _ old _ _ _ _ paid
      obtain ⟨size,new,ok,why,before⟩ := r
      exact ⟨u,y,n,m,ext_trans ext (post_extends ..),size,new,ok,why,
        (samePrior (post_extends ..) old).trans before⟩
    change f = _ at paid
    subst f
    obtain ⟨y,n,m,ok,why⟩ := posted_by st.sound.balance flow
    refine ⟨b,y,n,m,post_extends ..,rfl,fresh,ok,why,?_⟩
    have diff : ∀ x ∈ b.events, x.id ≠ e.id := by
      intro x hx same
      exact fresh (List.mem_map.mpr ⟨_,hx,same⟩)
    simp only [prior,priorHistory,slice,events_post,cutAt _ _ _ diff]
    rfl

theorem run_state {t : Terms} {p : Rules} {b v : Book} {es : List Event}
    (st : State p b) (terms : b.terms = t) (eligible : ∀ e ∈ es, NoK t e)
    (ok : run t (qualify p) b es = .ok v) : State p v := by
  induction es generalizing b with
  | nil => cases Except.ok.inj ok; exact st
  | cons e es ih =>
    rw [run] at ok
    split at ok
    · contradiction
    rename_i u first
    have next := step_state st terms (eligible _ (List.mem_cons_self ..)) first
    obtain ⟨_,f,_,_,rfl⟩ := step_ok first
    exact ih next terms (fun x m => eligible _ (List.mem_cons_of_mem _ m)) ok

theorem reached {t : Terms} {p : Rules} {b : Book} {es : List Event}
    (eligible : ∀ e ∈ es, NoK t e) (ok : run t (qualify p) (.initial t) es = .ok b) :
    State p b := run_state (init p t) rfl eligible ok

theorem calculated {i : Input} {a : Answer} (h : Model.evaluate i = .ok a) :
    State i.rules a.book := by
  have d := (graph _ _).mp h
  rw [← d.reading]
  exact reached (p := a.rules) (t := a.h.terms) (es := a.h.events)
    (fun _ m _ _ _ => Compare.D.noCreditor h m) (evaluate_run d.money)

structure Change (p : Rules) (b v : Book) (e : Event) (i : EventId) (q : Path)
    (d y n m : Nat) : Prop where
  permitted : Permit p b e i q d y n m
  prior : Model.review (priorHistory b.terms b e) p b i q =
    .ok ⟨i,q,y,d,m,b.reimbursed i q.pool⟩
  raw : Ledger.review b i (some q) = .ok ⟨i,q,y,d,m,b.reimbursed i q.pool⟩
  newBook : v = b.post e (repay i q d)
  after : query p v i q = .ok ⟨i,q,y,d,m,b.reimbursed i q.pool+n⟩
  balance : (m-v.reimbursed i q.pool) + n = m-b.reimbursed i q.pool
  balances : ∀ j k, v.reimbursed j k = b.reimbursed j k +
    if (i,q.pool) = (j,k) then n else 0
  other : ∀ j r c, (i,q.pool) ≠ (j,r.pool) → query p b j r = .ok c → query p v j r = .ok c
  external : v.remaining = b.remaining ∧ v.received = b.received ∧ v.cash = b.cash ∧
    v.offset = b.offset ∧ v.credited = b.credited ∧ v.excess = b.excess ∧
    (∀ role, v.creditedBy role = b.creditedBy role) ∧ (∀ j k, v.cost j k = b.cost j k)

theorem change_of_permit {p : Rules} {b : Book} {e : Event} {i : EventId} {q : Path}
    {d y n m : Nat} (sb : Sound b.terms.principal b) (ready : gate b e = none)
    (pm : Permit p b e i q d y n m) :
    Change p b (b.post e (repay i q d)) e i q d y n m := by
  have stepEq := post_internal sb ready pm
  have sv : Sound b.terms.principal (b.post e (repay i q d)) := by
    obtain ⟨fresh,_,_,check,eq⟩ := step_ok stepEq
    rw [eq]
    exact postSound sb fresh check
  obtain ⟨review,raw,_⟩ := beforePayment sb.balance pm
  obtain ⟨delta,res⟩ := afterPayment sb sv pm
  refine ⟨pm,review,raw,rfl,res,?_,?_,?_,?_⟩
  · rw [delta]
    have le := pm.room
    simp only [Money] at *; omega
  · intro j k
    simp [Book.post,Book.reimbursed,total_append,total,Line.reimbursed,repay,Line.amount,pm.event]
  · intro j r c ne ok
    apply untouched sb sv _ ok
    intro a u x s eq
    cases eq
    exact ne
  · simp [Book.post,Book.cash,Book.offset,Book.received,Book.credited,Book.excess,Book.creditedBy,
      Book.cost,repay,total_append,total,Line.creditedBy,Line.cost,Line.remaining,Line.credited,
      Line.excess,Line.received,Line.cash,Line.offset]
    intro j k
    cases k <;> simp [Line.credited,Line.excess,Line.received,Line.cash,Line.offset]

theorem internal_step {t : Terms} {p : Rules} {b : Book} {e : Event}
    (st : State p b) (terms : b.terms = t) (eligible : NoK t e) (ready : gate b e = none)
    (valid : Internal p b e) :
    ∃ v, step t (qualify p) b e = .ok v ∧ State p v ∧
      ∃ i q d y n m, Change p b v e i q d y n m := by
  subst t
  obtain ⟨i,q,d,y,n,m,pm⟩ := valid
  have h := post_internal st.sound ready pm
  exact ⟨_,h,step_state st rfl eligible h,i,q,d,y,n,m,change_of_permit st.sound ready pm⟩

theorem internal_actual {t : Terms} {p : Rules} {b v : Book} {e : Event}
    {x y w n : Nat} (st : State p b) (terms : b.terms = t)
    (paid : e.fact = .paid x y w n) (inside : y ≠ t.creditor)
    (ok : step t (qualify p) b e = .ok v) :
    w = x ∧ ∃ i q m, Change p b v e i q x y n m := by
  subst t
  have gateOk := ((internal_iff st.sound paid inside (p := p)).mp ⟨v,ok⟩).1
  obtain ⟨_,f,h,_,rfl⟩ := step_ok ok
  obtain ⟨i,q,m,pm,rfl,rfl⟩ := getPermit st.sound.balance paid inside h
  exact ⟨rfl,i,q,m,change_of_permit st.sound gateOk pm⟩

end Mixed.E
