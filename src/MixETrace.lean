import MixEStep
set_option autoImplicit false
namespace Mixed.E
open Life Life.Model Life.Ledger


theorem posted_by {p : Rules} {b : Book} {e : Event} {i d : Nat} {q : Path} {s : String}
    (bal : Balanced b.terms.principal b)
    (h : classify b.terms (qualify p) b e = .ok (.reimbursement i q d s)) :
    ∃ y n m, Permit p b e i q d y n m ∧ s = reason i q := by
  have event : ∃ x y w n, e.fact = .paid x y w n ∧ y ≠ b.terms.creditor := by
    have shape := Compare.B.classified h
    cases eq : e.fact <;> try (simp [classify,eq] at h)
    case paid x y w n =>
      refine ⟨x,y,w,n,rfl,?_⟩
      intro same
      simp [Compare.B.Shape, Compare.B.effect,eq,same] at shape
    case offsetApplied =>
      simp [Compare.B.Shape,Compare.B.effect,eq] at shape
  obtain ⟨x,y,w,n,f,inside⟩ := event
  obtain ⟨j,path,m,pm,same,_⟩ := getPermit bal f inside h
  cases same
  exact ⟨_,_,_,pm,rfl⟩

def Settled (p : Rules) (b : Book) : Prop :=
  ∀ i q, Paid b i q → ∃ c, query p b i q = .ok c

def Other (i : EventId) (k : Pool) (f : Flow) : Prop :=
  ∀ j q d s, f = .reimbursement j q d s → (j,q.pool) ≠ (i,k)

theorem untouched {p : Rules} {b : Book} {e : Event} {f : Flow} {i : EventId} {q : Path}
    (sb : Sound b.terms.principal b) (sv : Sound b.terms.principal (b.post e f))
    (otherKey : Other i q.pool f) {c : Claim} (h : query p b i q = .ok c) :
    query p (b.post e f) i q = .ok c := by
  obtain ⟨src,ag,le,si,sq,hr⟩ := (query_iff sb.balance).mp h
  have zero : (Line.mk e b.remaining f).reimbursed i q.pool = 0 := by
    cases f <;> try rfl
    simp only [Line.reimbursed, if_neg (otherKey _ _ _ _ rfl)]
  have amount : (b.post e f).reimbursed i q.pool = b.reimbursed i q.pool := by
    simp only [Book.post,Book.reimbursed,total_append,total,zero,Nat.add_zero]
  refine (query_iff (b := b.post e f) sv.balance).mpr
    ⟨source_up (post_extends ..) sb.once sv.once src,?_,amount.symm ▸ le,si,sq,hr.trans amount.symm⟩
  rintro old ⟨l,mem,d,s,flow⟩ same
  rcases mem_last mem with left|rfl
  · exact ag old ⟨l,left,d,s,flow⟩ same
  exact False.elim (otherKey _ _ _ _ flow (by rw [same]))

theorem postSound {b : Book} {e : Event} {f : Flow}
    (sb : Sound b.terms.principal b) (fresh : e.id ∉ b.ids)
    (check : checkFlow b ⟨e,b.remaining,f⟩ = none) :
    Sound (b.post e f).terms.principal (b.post e f) :=
  ⟨post_balance sb.balance e f,post_once sb.once e f fresh,post_within sb.within e f check⟩

theorem afterPayment {p : Rules} {b : Book} {e : Event} {i : EventId}
    {q : Path} {d y n m : Nat} (sb : Sound b.terms.principal b)
    (sv : Sound b.terms.principal (b.post e (repay i q d)))
    (h : Permit p b e i q d y n m) :
    let v := b.post e (repay i q d)
    v.reimbursed i q.pool = b.reimbursed i q.pool + n ∧
    query p v i q = .ok ⟨i,q,y,d,m,b.reimbursed i q.pool+n⟩ := by
  let v := b.post e (repay i q d)
  have amount : v.reimbursed i q.pool = b.reimbursed i q.pool + n := by
    simp [v,Book.post,Book.reimbursed,total_append,total,Line.reimbursed,repay,Line.amount,h.event]
  refine ⟨amount,(query_iff (b := v) sv.balance).mpr
    ⟨source_up (post_extends ..) sb.once sv.once h.source,?_,?_,rfl,rfl,amount.symm⟩⟩
  · rintro old ⟨l,mem,x,s,flow⟩ same
    rcases mem_last mem with left|rfl
    · exact h.previous old ⟨l,left,x,s,flow⟩ same
    cases flow
    rfl
  · rw [amount]; exact h.room

theorem keep_settled {p : Rules} {b : Book} {e : Event} {f : Flow}
    (sb : Sound b.terms.principal b) (sv : Sound b.terms.principal (b.post e f))
    (inv : Settled p b) (posted : classify b.terms (qualify p) b e = .ok f) :
    Settled p (b.post e f) := by
  intro i q paid
  by_cases off : Other i q.pool f
  · obtain ⟨l,mem,d,s,flow⟩ := paid
    rcases mem_last mem with old|rfl
    · obtain ⟨c,h⟩ := inv i q ⟨l,old,d,s,flow⟩
      exact ⟨c,untouched sb sv off h⟩
    exact False.elim (off _ _ _ _ flow rfl)
  · unfold Other at off
    simp only [ne_eq, Classical.not_forall, Classical.not_imp, Classical.not_not] at off
    obtain ⟨j,path,d,s,rfl,eq⟩ := off
    obtain ⟨rfl,pool⟩ := Prod.mk.inj eq
    obtain ⟨y,n,m,h,rfl⟩ := posted_by sb.balance posted
    have same : q = path := by
      obtain ⟨l,mem,x,s,flow⟩ := paid
      rcases mem_last mem with left|rfl
      · exact h.previous q ⟨l,left,x,s,flow⟩ pool.symm
      cases flow; rfl
    subst q
    exact ⟨_,(afterPayment sb sv h).2⟩


theorem exclusive {p : Rules} {b : Book} (sb : Sound b.terms.principal b)
    (inv : Settled p b) {i : EventId} {q r : Path}
    (hq : Paid b i q) (hr : Paid b i r) (pool : q.pool = r.pool) : q = r := by
  obtain ⟨_,h⟩ := inv i r hr
  exact ((query_iff sb.balance).mp h).2.1 q hq pool


theorem ownCash {p : Rules} {b : Book} {e : Event} {x w n y : Nat} {s : String}
    (h : e.fact = .paid x b.terms.creditor w n)
    (cash : qualify p (priorHistory b.terms b e) b e = .cash y s) :
    y = x ∧ p.funds = .ownExpense ∧
    (debt (priorHistory b.terms b e) p).debtor w = some true := by
  simp only [qualify,h,show (priorHistory b.terms b e).terms = b.terms from rfl,
    bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at cash
  split at cash
  · contradiction
  split at cash
  · contradiction
  rename_i own
  split at cash
  · contradiction
  rename_i debtor
  refine ⟨?_,by simpa using own,by simpa using debtor⟩
  split at cash
  · rename_i pay
    have eq : x = b.terms.surety := by simpa using pay
    exact (approvedPayment cash).1.trans eq.symm
  repeat' first | contradiction | split at cash
  all_goals cases cash; rfl

def Funded (p : Rules) (t : Terms) (l : Line) : Prop :=
  (∃ x w n r s, l.event.fact = .paid x t.creditor w n ∧ l.flow = .cash r x s ∧
    roleOf t x = some r ∧ p.funds = .ownExpense ∧ l.credited = min l.prior n ∧
    l.excess = n - l.prior) ∨
  (∃ w n z s, l.event.fact = .offsetApplied w n ∧ l.flow = .offset w z s ∧
    n ≤ l.prior ∧ l.credited = n ∧ l.excess = 0)

theorem cash_origin {p : Rules} {b : Book} {e : Event} {r : Role} {y : Nat} {s : String}
    (posted : classify b.terms (qualify p) b e = .ok (.cash r y s)) :
    ∃ w n, e.fact = .paid y b.terms.creditor w n ∧ roleOf b.terms y = some r ∧
      p.funds = .ownExpense := by
  have shape := Compare.B.classified posted
  cases eq : e.fact <;> try (simp [classify,eq] at posted)
  case paid x z w n =>
    have dest := Compare.B.dest_paid (priorHistory b.terms b e) p b e eq
    generalize qa : qualify p (priorHistory b.terms b e) b e = decision at posted dest
    cases decision <;> simp only [Compare.B.Dest] at dest <;> try contradiction
    all_goals
      simp only [classifyPayment,bind,Except.bind,pure,Except.pure,throw,throwThe,
        MonadExceptOf.throw] at posted
      repeat' first | contradiction | split at posted
      all_goals cases Except.ok.inj posted
    change z = b.terms.creditor at dest
    subst z
    obtain ⟨same,own,_⟩ := ownCash eq qa
    subst x
    exact ⟨w,n,rfl,by assumption,own⟩
  case offsetApplied =>
    simp [Compare.B.Shape,Compare.B.effect,eq] at shape

theorem funded {p : Rules} {b : Book} {e : Event} {f : Flow}
    (posted : classify b.terms (qualify p) b e = .ok f)
    (pos : 0 < (Line.mk e b.remaining f).received) :
    Funded p b.terms ⟨e,b.remaining,f⟩ := by
  have shape := Compare.B.classified posted
  cases f <;> try (simp [Line.received,Line.cash,Line.offset] at pos)
  case cash r x s =>
    obtain ⟨w,n,ev,who,own⟩ := cash_origin posted
    refine Or.inl ⟨x,w,n,r,s,ev,rfl,who,own,?_⟩
    simp [Line.credited,Line.excess,Line.received,Line.cash,Line.offset,Line.amount,ev]
  case offset w z s =>
    cases eq : e.fact <;> simp [Compare.B.Shape,Compare.B.effect,eq] at shape
    case paid _ dest _ _ =>
      by_cases he : dest = b.terms.creditor <;> simp [he] at shape
    case offsetApplied x n =>
      have le : n ≤ b.remaining := shape.2.2
      obtain ⟨rfl,_⟩ := shape
      refine Or.inr ⟨w,n,z,s,eq,rfl,le,?_⟩
      simp [Line.credited,Line.excess,Line.received,Line.cash,Line.offset,Line.amount,eq,
        Nat.min_eq_right le,Nat.sub_eq_zero_of_le le]

end Mixed.E
