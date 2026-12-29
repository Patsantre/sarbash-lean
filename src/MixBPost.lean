import MixBStep

set_option autoImplicit false
namespace Mixed.B
open Life Life.Model Life.Ledger

variable {t : Terms} {p : Rules} {b v : Book} {e : Event} {f : Flow}
  {x y w n : Nat} {a : Recourse} {c : Claim}

theorem last_mem {α : Type} {xs : List α} {x y : α} (h : x ∈ xs ++ [y]) :
    x ∈ xs ∨ x = y := by
  induction xs with
  | nil => exact .inr (by simpa using h)
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact .inl (.head ..)
    · exact (ih m).imp (.tail _) id

theorem found {ls : List Line} {i : EventId} {l : Line}
    (hit : ls.find? (fun z => z.event.id == i) = some l) :
    l ∈ ls ∧ l.event.id = i ∧ ∀ tail,
      (ls ++ tail).find? (fun z => z.event.id == i) = some l := by
  induction ls with
  | nil => contradiction
  | cons u us ih =>
    cases he : u.event.id == i <;> simp only [List.find?_cons,he] at hit
    · obtain ⟨m,r,ext⟩ := ih hit
      exact ⟨.tail _ m,r,fun tail => by simp [List.find?_cons,he,ext]⟩
    · cases hit
      exact ⟨.head _,by simpa using he,fun tail => by simp [List.find?_cons,he]⟩

theorem prior_stable {l : Line} (mem : l ∈ b.entries) (t : Terms)
    (day day' : Day) (tail : List Event) :
    prior ⟨t,day',b.events ++ tail⟩ l.event = prior ⟨t,day,b.events⟩ l.event := by
  have inEvents : l.event ∈ b.events := List.mem_map_of_mem _ mem
  unfold prior
  simp only
  generalize b.events = xs at inEvents ⊢
  induction xs with
  | nil => contradiction
  | cons e es ih =>
    rcases List.mem_cons.mp inEvents with rfl | m
    · simp [List.takeWhile]
    · have eq := congrArg History.events (ih m)
      simp only at eq
      cases test : e.id != l.event.id <;> simp [List.takeWhile,test,eq]


structure Unchanged (b v : Book) : Prop where
  left : v.remaining = b.remaining
  cash : v.cash = b.cash
  offset : v.offset = b.offset
  received : v.received = b.received
  credited : v.credited = b.credited
  excess : v.excess = b.excess
  byRole : ∀ r, v.creditedBy r = b.creditedBy r
  forWhom : ∀ who, v.suretyFor who = b.suretyFor who
  costs : ∀ i k, v.cost i k = b.cost i k

def plus (c : Claim) (n : Money) : Claim := {c with recovered := c.recovered + n}

theorem internal_delta {s : String} (paid : e.fact = .paid x y w n)
    (post : v = b.post e (.reimbursement a.source a.path x s)) :
    Unchanged b v ∧ ∀ i k, v.reimbursed i k = b.reimbursed i k +
      (if (a.source,a.path.pool) = (i,k) then n else 0) := by
  subst v
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals
    simp [Book.post,Book.cash,Book.offset,Book.received,Book.credited,Book.excess,
      Book.creditedBy,Book.suretyFor,Book.cost,Book.reimbursed,total_append,total,
      Line.creditedBy,Line.cost,Line.reimbursed,Line.amount,paid,Line.remaining,
      Line.credited,Line.excess,Line.received,Line.cash,Line.offset]
  intro i k; cases k <;> simp



theorem reviewed_after {s : String} (paid : e.fact = .paid x y w n)
    (ok : Inside t p b e x y w n a c)
    (post : v = b.post e (.reimbursement a.source a.path x s)) :
    Model.review ⟨t,e.day,v.events⟩ p v a.source a.path = .ok (plus c n) ∧
    Ledger.review v a.source (some a.path) = .ok (plus c n) ∧
    (plus c n).due + n = c.due := by
  obtain ⟨ext,inc⟩ := internal_delta paid post
  obtain ⟨l,hl,fit,bear,ent⟩ := ok.src.origin
  obtain ⟨mem,_,lookup⟩ := found hl
  have src : Source ⟨t,e.day,v.events⟩ p v a (plus c n) := by
    refine ⟨⟨l,?_,?_,bear,?_⟩,?_,ok.src.key,ok.src.basis,?_⟩
    · rw [post]; exact lookup _
    · rw [post,events_post]
      unfold fits
      rw [prior_stable mem t e.day e.day]
      exact fit
    · have same : v.terms = b.terms := by rw [post];rfl
      change entitlement v.terms v l a.path = .ok (c.debtor,c.limit)
      rw [same]
      unfold entitlement
      rw [ext.left,ext.credited]
      exact ent
    · apply List.all_eq_true.mpr
      intro row h
      rw [post] at h
      change row ∈ b.entries ++ [_] at h
      rcases last_mem h with inOld | here
      · exact List.all_eq_true.mp ok.src.compatible row inOld
      · subst row
        simp [Line.compatible]
    · simp [plus,inc,ok.src.recorded]
  have r := source_read src ok.available
  refine ⟨r.1,r.2,?_⟩
  have := ok.available
  simp only [plus,Claim.due,Money] at *
  omega



theorem reimbursement (ok : step t (qualify p) b e = .ok v)
    (paid : e.fact = .paid x y w n) (dest : y ≠ t.creditor) :
    ∃ a c s, Inside t p b e x y w n a c ∧ a.payment = e.id ∧
      v = b.post e (.reimbursement a.source a.path x s) ∧ Unchanged b v ∧
      (∀ i k, v.reimbursed i k = b.reimbursed i k +
        (if (a.source,a.path.pool) = (i,k) then n else 0)) ∧
      Model.review (priorHistory t b e) p b a.source a.path = .ok c ∧
      Model.review ⟨t,e.day,v.events⟩ p v a.source a.path = .ok (plus c n) ∧
      Ledger.review v a.source (some a.path) = .ok (plus c n) ∧
      (plus c n).due + n = c.due := by
  obtain ⟨_,f,hc,hf,hv⟩ := step_ok ok
  have tag := posted hc hf
  simp only [Posted,paid,if_neg dest] at tag
  obtain ⟨a,c,s,h,rfl⟩ := tag
  have m : a ∈ p.reimbursements.filter (fun k => k.payment == e.id) := by rw [h.tag]; simp
  have id : a.payment = e.id := by simpa using (List.mem_filter.mp m).2
  obtain ⟨ext,inc⟩ := internal_delta paid hv
  have room : c.recovered ≤ c.limit := Nat.le_trans (Nat.le_add_right ..) h.available
  exact ⟨a,c,s,h,id,hv,ext,inc,(source_read h.src room).1,reviewed_after paid h hv⟩

theorem cash (dist : Timeline.Distinct t) (ok : step t (qualify p) b e = .ok v)
    (paid : e.fact = .paid x t.creditor w n) :
    Outside t p b e x w n ∧
    v.remaining = b.remaining - n ∧ v.cash = b.cash + n ∧ v.offset = b.offset ∧
    v.credited = b.credited + min b.remaining n ∧ v.excess = b.excess + (n-b.remaining) ∧
    v.creditedBy .surety = b.creditedBy .surety + (if x = t.surety then min b.remaining n else 0) ∧
    (∀ i k, v.reimbursed i k = b.reimbursed i k) := by
  obtain ⟨_,f,cl,hf,rfl⟩ := step_ok ok
  have tag := posted cl hf
  simp only [Posted,paid,ite_true] at tag
  obtain ⟨h,r,s,role,rfl⟩ := tag
  refine ⟨h,?_⟩
  simp [Book.post,Book.cash,Book.offset,Book.credited,Book.excess,Book.creditedBy,
    Book.reimbursed,total_append,total,Line.creditedBy,Line.reimbursed,Line.amount,paid,
    Line.remaining,Line.credited,Line.excess,Line.received,Line.cash,Line.offset,
    Compare.B.suretyRole dist role]

theorem offset (ok : step t (qualify p) b e = .ok v)
    (fact : e.fact = .offsetApplied w n) :
    Offset t p b e w n ∧
    (∃ s, v = b.post e (.offset w (signer t p w) s)) ∧
    v.remaining + n = b.remaining ∧ v.cash = b.cash ∧ v.offset = b.offset + n ∧
    v.credited = b.credited + n ∧ v.excess = b.excess ∧
    (∀ r, v.creditedBy r = b.creditedBy r) ∧ (∀ i k, v.reimbursed i k = b.reimbursed i k) := by
  obtain ⟨_,f,cl,hf,rfl⟩ := step_ok ok
  have tag := posted cl hf
  simp only [Posted,fact] at tag
  obtain ⟨h,s,rfl⟩ := tag
  refine ⟨h,⟨s,rfl⟩,?_⟩
  simp [Book.post,Book.cash,Book.offset,Book.credited,Book.excess,Book.creditedBy,
    Book.reimbursed,total_append,total,Line.creditedBy,Line.reimbursed,Line.amount,fact,
    Line.remaining,Line.credited,Line.excess,Line.received,Line.cash,Line.offset,
    Nat.min_eq_right h.fits,Nat.sub_eq_zero_of_le h.fits,Nat.sub_add_cancel h.fits]

theorem repeat_gate (mem : e.id ∈ b.ids) (t : Terms) (p : Rules) :
    step t (qualify p) b e =
      .error (if e ∈ b.events then .repeated e.id else .conflicting e.id) := by
  by_cases equal : e ∈ b.events <;> simp [step,gate,mem,equal]

theorem equal_cash {z : Book} {e' : Event} {x' w' : Nat} (d : Timeline.Distinct t)
    (s : step t (qualify p) b e = .ok v) (s' : step t (qualify p) v e' = .ok z)
    (h : e.fact = .paid x t.creditor w n) (h' : e'.fact = .paid x' t.creditor w' n) :
    e.id ≠ e'.id ∧ z.cash = b.cash + 2*n ∧ z.remaining = b.remaining - 2*n ∧
    z.excess = b.excess + (2*n - b.remaining) := by
  constructor
  · intro eq
    obtain ⟨_,_,_,_,rfl⟩ := step_ok s
    apply (step_ok s').1
    rw [ids_post,eq]
    exact List.mem_append_of_mem_right _ (.head ..)
  · have first := (cash d s h).2
    have second := (cash d s' h').2
    simp only [Money] at *
    omega

end Mixed.B
