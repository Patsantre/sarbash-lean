import MixEStable
set_option autoImplicit false
namespace Mixed.E
open Life Life.Model Life.Ledger

def reason (i : EventId) (q : Path) := s!"отдельная гипотеза #{i}, {repr q}"

theorem reason_ok (i : EventId) (q : Path) : some (reason i q) ≠ some "" := by
  intro h
  have no := congrArg (fun s : String => s.data.head?) (Option.some.inj h)
  change some 'о' = (none : Option Char) at no
  contradiction



structure Permit (p : Rules) (b : Book) (e : Event) (i : EventId) (q : Path)
    (d y n m : Nat) : Prop where
  event : e.fact = .paid d y d n
  inside : y ≠ b.terms.creditor
  size : 0 < n
  payer : known b.terms d = true
  destination : known b.terms y = true
  different : d ≠ y
  tag : p.reimbursements.filter (fun a => a.payment == e.id) = [⟨e.id,i,q⟩]
  source : Source p b i q y d m
  previous : Agrees b i q
  room : b.reimbursed i q.pool + n ≤ m

def Internal (p : Rules) (b : Book) (e : Event) : Prop :=
  ∃ i q d y n m, Permit p b e i q d y n m

def repay (i : EventId) (q : Path) (d : Person) := Flow.reimbursement i q d (reason i q)

theorem beforePayment {p : Rules} {b : Book} {e : Event} {i : EventId}
    {q : Path} {d y n m : Nat} (bal : Balanced b.terms.principal b)
    (h : Permit p b e i q d y n m) :
    let c : Claim := ⟨i,q,y,d,m,b.reimbursed i q.pool⟩
    Model.review (priorHistory b.terms b e) p b i q = .ok c ∧
    Ledger.review b i (some q) = .ok c ∧ n ≤ c.due := by
  have room := h.room
  have le : b.reimbursed i q.pool ≤ m := Nat.le_trans (Nat.le_add_right ..) room
  obtain ⟨l,hit,_,ex⟩ := h.source
  dsimp only [Claim.due]
  refine ⟨?_,(ledger_iff bal).mpr ⟨_,hit,ex,h.previous,le,rfl,rfl,rfl⟩,?_⟩
  · rw [show priorHistory b.terms b e = slice b e.day from rfl,clock]
    exact (query_iff bal).mpr ⟨h.source,h.previous,le,rfl,rfl,rfl⟩
  · exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact room)

theorem post_internal {p : Rules} {b : Book} {e : Event} {i : EventId}
    {q : Path} {d y n m : Nat} (sound : Sound b.terms.principal b)
    (ready : gate b e = none) (h : Permit p b e i q d y n m) :
    step b.terms (qualify p) b e = .ok (b.post e (repay i q d)) := by
  obtain ⟨r,raw,due⟩ := beforePayment sound.balance h
  have qual : qualify p (priorHistory b.terms b e) b e =
      .reimburse i q d (reason i q) := by
    have dest : (y != b.terms.creditor) = true := by simpa using h.inside
    simp only [qualify,h.event,show (priorHistory b.terms b e).terms = b.terms from rfl,
      dest,↓reduceIte,Model.internal,h.tag,r]
    rfl
  have flow : classify b.terms (qualify p) b e = .ok (repay i q d) := by
    have diff : (d == y) = false := by simpa using h.different
    simp only [classify,h.event,qual,classifyPayment,h.payer,h.destination,diff,
      Nat.ne_of_gt h.size, raw,Nat.not_lt.mpr due,bne_self_eq_false,Bool.not_true,
      Bool.false_or,Bool.false_eq_true,↓reduceIte,pure,Except.pure,bind,Except.bind]
    rfl
  obtain ⟨l,hit,_,ex⟩ := h.source
  have room : n ≤ b.cost i q.pool - b.reimbursed i q.pool := by
    rw [exactCost sound.once hit]
    exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.le_trans h.room (expense_le ex))
  have check : checkFlow b ⟨e,b.remaining,repay i q d⟩ = none := by
    simp only [checkFlow,repay, Line.motive,reason_ok,↓reduceIte,Line.amount,h.event,room]
  simp only [step,ready,flow,check]

theorem getPermit {p : Rules} {b : Book} {e : Event} {f : Flow} {x y w n : Nat}
    (bal : Balanced b.terms.principal b) (paid : e.fact = .paid x y w n)
    (inside : y ≠ b.terms.creditor) (flow : classify b.terms (qualify p) b e = .ok f) :
    ∃ i q m, Permit p b e i q x y n m ∧ f = repay i q x ∧ w = x := by
  have dest : (y != b.terms.creditor) = true := by simpa using inside
  simp only [classify,paid,qualify,show (priorHistory b.terms b e).terms = b.terms from rfl,
    dest,↓reduceIte, Model.internal] at flow
  have bad (s : String) :
      classifyPayment b.terms b e x y w n (.unknown s) ≠ .ok f := by
    intro h
    simp only [classifyPayment,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
    repeat' first | contradiction | split at h
  split at flow
  · rename_i tag single
    split at flow
    · exact False.elim (bad _ flow)
    rename_i c reviewed
    have hm : tag.payment = e.id := by
      have mem : tag ∈ p.reimbursements.filter (fun a => a.payment == e.id) := by
        rw [single]; exact List.mem_cons_self ..
      exact (beq_iff_eq ..).mp (List.mem_filter.mp mem).2
    rw [show priorHistory b.terms b e = slice b e.day from rfl,clock] at reviewed
    obtain ⟨src,ag,le,si,sq,hr⟩ := (query_iff bal).mp reviewed
    obtain ⟨l,hit,_,ex⟩ := src
    have raw := (ledger_iff bal (i := tag.source) (q := tag.path) (c := c)).mpr
      ⟨l,hit,ex,ag,le,si,sq,hr⟩
    simp only [classifyPayment,raw,bind,Except.bind,pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw] at flow
    repeat' first | contradiction | split at flow
    rename_i nz persons right bound
    simp at persons right
    obtain ⟨⟨⟨hx,hy⟩,_⟩,diff⟩ := persons
    obtain ⟨⟨⟨dx,cy⟩,_⟩,wx⟩ := right
    subst w x y
    refine ⟨tag.source,tag.path,c.limit,
      ⟨paid,inside,Nat.pos_of_ne_zero nz,hx,hy,diff,?_,⟨_,hit,by assumption,ex⟩,ag,?_⟩,
      (Except.ok.inj flow).symm,rfl⟩
    · rw [single,← hm]
    · simp only [Claim.due,hr,Money] at *
      omega
  · exact False.elim (bad _ flow)
  · exact False.elim (bad _ flow)

theorem internal_iff {p : Rules} {b : Book} {e : Event} {x y w n : Nat}
    (sound : Sound b.terms.principal b) (paid : e.fact = .paid x y w n)
    (inside : y ≠ b.terms.creditor) :
    (∃ v, step b.terms (qualify p) b e = .ok v) ↔ gate b e = none ∧ Internal p b e := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨_,_,flow,_,_⟩ := step_ok h
    obtain ⟨i,q,m,ok,_⟩ := getPermit sound.balance paid inside flow
    refine ⟨?_,i,q,x,y,n,m,ok⟩
    unfold step at h
    split at h
    · contradiction
    assumption
  · rintro ⟨ready,i,q,d,z,a,m,ok⟩
    exact ⟨_,post_internal sound ready ok⟩

end Mixed.E
