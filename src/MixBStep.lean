import EqB




set_option autoImplicit false
namespace Mixed.B
open Life Life.Model Life.Ledger

variable {t : Terms} {p : Rules} {b v : Book} {e : Event} {f : Flow}
  {x y w n : Nat} {a : Recourse} {c : Claim}

def signer (t : Terms) (p : Rules) (w : Person) : Person :=
  if p.offsetBy = .creditor then t.creditor else w



structure Source (h : History) (p : Rules) (b : Book) (a : Recourse) (c : Claim) : Prop where
  origin : ∃ l, b.lookup a.source = some l ∧ fits h p l a.path = true ∧
    l.bearer = some c.holder ∧
    entitlement b.terms b l a.path = .ok (c.debtor,c.limit)
  compatible : b.entries.all (fun l => l.compatible a.source a.path) = true
  key : c.source = a.source
  basis : c.path = a.path
  recorded : c.recovered = b.reimbursed a.source a.path.pool

structure Inside (t : Terms) (p : Rules) (b : Book) (e : Event)
    (x y w n : Nat) (a : Recourse) (c : Claim) : Prop where
  tag : p.reimbursements.filter (fun k => k.payment == e.id) = [a]
  src : Source (priorHistory t b e) p b a c
  payer : x = c.debtor
  payee : y = c.holder
  purpose : w = x
  positive : 0 < n
  available : c.recovered + n ≤ c.limit
  resource : b.reimbursed a.source a.path.pool + n ≤ b.cost a.source a.path.pool



structure Outside (t : Terms) (p : Rules) (b : Book) (e : Event)
    (x w n : Nat) : Prop where
  positive : 0 < n
  own : p.funds = .ownExpense
  plain : p.reimbursements.any (fun k => k.payment == e.id) = false
  owes : (debt (priorHistory t b e) p).debtor w = some true
  party : ∃ k, Compare.B.Payer (priorHistory t b e) p (Compare.B.readZ b) k x w n

structure Offset (t : Terms) (p : Rules) (b : Book) (e : Event)
    (w n : Nat) : Prop where
  positive : 0 < n
  fits : n ≤ b.remaining
  liable : (debt (priorHistory t b e) p).debtor w = some true
  mode : p.offsetBy ≠ .unverified



def Guard (t : Terms) (p : Rules) (b : Book) (e : Event) : Prop :=
  match e.fact with
  | .paid x y w n => if y = t.creditor then Outside t p b e x w n
                     else ∃ a c, Inside t p b e x y w n a c
  | .offsetApplied w n => Offset t p b e w n
  | _ => True

def Posted (t : Terms) (p : Rules) (b : Book) (e : Event) (f : Flow) : Prop :=
  match e.fact with
  | .paid x y w n =>
    if y = t.creditor then
      Outside t p b e x w n ∧ ∃ r s, roleOf t x = some r ∧ f = .cash r x s
    else ∃ a c s, Inside t p b e x y w n a c ∧ f = .reimbursement a.source a.path x s
  | .offsetApplied w n =>
    Offset t p b e w n ∧ ∃ s, f = .offset w (signer t p w) s
  | _ => f = .unchanged

theorem source_read {h : History} (s : Source h p b a c) (room : c.recovered ≤ c.limit) :
    Model.review h p b a.source a.path = .ok c ∧
    Ledger.review b a.source (some a.path) = .ok c := by
  obtain ⟨l,hl,hf,hb,ent⟩ := s.origin
  have len : b.reimbursed a.source a.path.pool ≤ c.limit := s.recorded ▸ room
  have rev : Ledger.review b a.source (some a.path) = .ok c := by
    simp [Ledger.review,hl,hb,ent,s.compatible,Nat.not_lt_of_le len,bind,Except.bind,
      pure,Except.pure]
    rw [← s.key,← s.basis]
    have eq := s.recorded
    rw [← s.key,← s.basis] at eq
    rw [← eq]
  exact ⟨by simp [Model.review,hl,hf,rev],rev⟩

theorem read_source {h : History} (r : Model.review h p b a.source a.path = .ok c) :
    Source h p b a c := by
  unfold Model.review at r
  split at r
  · contradiction
  next l hl =>
    split at r
    · next hf =>
      simp only [Ledger.review,hl,bind,Except.bind,pure,Except.pure,throw,throwThe,
        MonadExceptOf.throw] at r
      repeat' first | contradiction | split at r
      cases Except.ok.inj r
      exact ⟨⟨l,hl,hf,by assumption,by assumption⟩,by simp_all,rfl,rfl,rfl⟩
    · contradiction

theorem inside_next (row : Timeline.GoodAt t b.events e)
    (paid : e.fact = .paid x y w n) (dest : y ≠ t.creditor)
    (ok : Inside t p b e x y w n a c) :
    ∃ s, step t (qualify p) b e = .ok (b.post e (.reimbursement a.source a.path x s)) := by
  have names := row.named
  rw [paid] at names
  obtain ⟨nx,ny,nw,diff⟩ := names
  have kx : known t x = true := by
    change (Timeline.nonCreditor t x || x == t.creditor) = true
    simp [nx]
  have ky : known t y = true := by
    change (Timeline.nonCreditor t y || y == t.creditor) = true
    simp [ny.resolve_right dest]
  have kw : known t w = true := by
    change debtorRole t w = true at nw
    simp [known,nw]
  have room : c.recovered ≤ c.limit := Nat.le_trans (Nat.le_add_right ..) ok.available
  obtain ⟨r,u⟩ := source_read ok.src room
  have q : ∃ s, qualify p (priorHistory t b e) b e = .reimburse a.source a.path x s ∧
      s ≠ "" := by
    have neq : (y != (priorHistory t b e).terms.creditor) = true := by
      change (y != t.creditor) = true; simpa using dest
    simp only [qualify,paid,neq,↓reduceIte,Model.internal,ok.tag,r]
    exact ⟨_,rfl,Compare.B.nonempty_text rfl⟩
  obtain ⟨s,qual,ne⟩ := q
  have pos := Nat.ne_of_gt ok.positive
  have due : ¬ n > c.due := by
    have := ok.available
    unfold Claim.due
    simp only [Money] at *; omega
  have left : n ≤ b.cost a.source a.path.pool - b.reimbursed a.source a.path.pool := by
    have := ok.resource
    simp only [Money] at *; omega
  refine ⟨s,?_⟩
  simp [step,Compare.B.step_gate row,classify,paid,qual,classifyPayment,pos,kx,ky,kw,
    diff,bind,Except.bind,pure,Except.pure,u,← ok.payer,← ok.payee,ok.purpose,due,
    checkFlow,Line.motive,ne,Line.amount,left]

theorem guard_next (row : Timeline.GoodAt t b.events e) (ok : Guard t p b e) :
    ∃ v, step t (qualify p) b e = .ok v := by
  cases he : e.fact <;> try
    (simp [step,Compare.B.step_gate row,classify,he,checkFlow,Line.motive]; done)
  case paid x y w n =>
    simp only [Guard,he] at ok
    split at ok
    · next eq =>
      subst y
      obtain ⟨k,party⟩ := ok.party
      obtain ⟨s,qual,ne⟩ := Compare.B.qualify_cash (h := priorHistory t b e)
        (b := b) he ok.own ok.plain ok.owes party
      exact Compare.B.ready_cash he row (Nat.ne_of_gt ok.positive) ne qual
    · next dest =>
      obtain ⟨a,c,inside⟩ := ok
      obtain ⟨s,hs⟩ := inside_next row he dest inside
      exact ⟨_,hs⟩
  case offsetApplied w n =>
    simp only [Guard,he] at ok
    have names := row.named
    rw [he] at names
    change debtorRole t w = true at names
    obtain ⟨s,qual,ne⟩ := Compare.B.qualify_offset (h := priorHistory t b e)
      (b := b) he ok.liable ok.mode
    have legal : ((if p.offsetBy = .creditor then t.creditor else w) != t.creditor &&
        (if p.offsetBy = .creditor then t.creditor else w) != w) = false := by
      split <;> simp
    simp only [step,Compare.B.step_gate row,classify,he,qual,classifyOffset,
      Nat.ne_of_gt ok.positive,names,legal,show (priorHistory t b e).terms = t from rfl,
      Nat.not_lt_of_le ok.fits,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      bind,Except.bind,pure,Except.pure]
    simp [checkFlow,Line.motive,ne]

theorem backing {h : History} {holder : Person} {s : String}
    (q : guarantor h p b w n = .cash holder s) :
    holder = h.terms.surety ∧ ∃ k, Compare.B.Backed h p (Compare.B.readZ b) k w n := by
  unfold guarantor at q
  split at q
  · contradiction
  next r evaluated =>
    split at q
    · next contract pos pol sided =>
      split at q
      · next yes =>
        cases q
        obtain ⟨cover,cap⟩ := (Bool.and_eq_true _ _).mp yes
        cases hm : pos.covered with
        | none => simp [hm,Option.any] at cap
        | some m =>
          obtain ⟨frame,valid,rfl⟩ := Surety.evaluated evaluated
          exact ⟨rfl,contract.issued.id,frame,contract,pos,m,valid,pol,rfl,sided,
            by simpa using cover,hm,by simpa [hm,Option.any] using cap⟩
      · contradiction
    · contradiction

theorem cash_facts {holder : Person} {s : String}
    (paid : e.fact = .paid x t.creditor w n) (pos : 0 < n)
    (q : qualify p (priorHistory t b e) b e = .cash holder s) :
    Outside t p b e x w n ∧ holder = x := by
  simp only [qualify,paid,show (priorHistory t b e).terms = t from rfl,
    bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at q
  split at q
  · contradiction
  next plain =>
    split at q
    · contradiction
    next own =>
      split at q
      · contradiction
      next role =>
        have base := fun h : ∃ k, Compare.B.Payer (priorHistory t b e) p (Compare.B.readZ b)
            k x w n => Outside.mk (t := t) (p := p) (b := b) (e := e) pos
              (by simpa using own) (Bool.eq_false_iff.mpr plain) (by simpa using role) h
        split at q
        · next sx =>
          obtain ⟨holderEq,k,insured⟩ := backing q
          have ex : x = t.surety := by simpa using sx
          exact ⟨base ⟨k,by simp only [Compare.B.Payer,priorHistory,if_pos ex]; exact insured⟩,
            holderEq.trans ex.symm⟩
        next ns =>
          have diff : x ≠ t.surety := by simpa using ns
          split at q
          · contradiction
          next owes =>
            refine ⟨base ⟨0,?_⟩,?_⟩
            · simp only [Compare.B.Payer,priorHistory,if_neg diff]
              refine ⟨by simpa using owes,?_⟩
              split at q
              · exact .inl (by simpa using (show (x == w) = true from by assumption))
              split at q
              · next z => exact .inr (by simpa [and_assoc] using z)
              · contradiction
            · repeat' first | contradiction | split at q
              all_goals cases q; rfl

theorem internal_facts {ref : EventId} {path : Path} {holder : Nat} {s : String}
    (paid : e.fact = .paid x y w n) (dest : y ≠ t.creditor)
    (q : qualify p (priorHistory t b e) b e = .reimburse ref path holder s)
    (cl : classifyPayment t b e x y w n (.reimburse ref path holder s) = .ok f)
    (ok : checkFlow b ⟨e,b.remaining,f⟩ = none) :
    ∃ a c s, Inside t p b e x y w n a c ∧ f = .reimbursement a.source a.path x s := by
  have diff : (y != (priorHistory t b e).terms.creditor) = true := by
    change (y != t.creditor) = true; simpa using dest
  simp only [qualify,paid,diff,↓reduceIte,Model.internal] at q
  split at q
  · next r tag =>
    split at q
    · contradiction
    next claim rev =>
      cases q
      have src := read_source (a := r) rev
      have rr := (source_read src (by
        have u := rev
        unfold Model.review at u
        split at u
        · contradiction
        split at u
        · have := (review_sound u).2.2.2.1
          exact Nat.le.intro (by rw [Nat.add_comm]; exact this)
        · contradiction)).2
      simp only [classifyPayment,rr,bind,Except.bind,pure,Except.pure,throw,throwThe,
        MonadExceptOf.throw] at cl
      split at cl
      · contradiction
      next pos =>
        split at cl
        · contradiction
        split at cl
        · contradiction
        next names =>
          split at cl
          · contradiction
          next available =>
            cases Except.ok.inj cl
            simp [or_assoc] at names
            simp only [checkFlow] at ok
            split at ok
            · contradiction
            split at ok
            · next room =>
              simp only [Line.amount,paid] at room
              simp only [Claim.due] at available
              have bound := (review_sound rr).2.2.2.1
              refine ⟨r,claim,_,⟨tag,src,names.1,names.2.1,names.2.2.2,
                Nat.pos_of_ne_zero pos,?_,?_⟩,rfl⟩
              all_goals simp only [Money] at *; omega
            · contradiction
  · contradiction
  · contradiction

theorem posted (cl : classify t (qualify p) b e = .ok f)
    (ok : checkFlow b ⟨e,b.remaining,f⟩ = none) : Posted t p b e f := by
  cases he : e.fact <;> simp only [Posted,classify,he,Except.ok.injEq] at cl ⊢ <;>
    try exact cl.symm
  case paid x y w n =>
    have dst := Compare.B.dest_paid (priorHistory t b e) p b e he
    change Compare.B.Dest t y _ at dst
    generalize q : qualify p (priorHistory t b e) b e = d at cl dst
    cases d <;> simp only [Compare.B.Dest] at dst <;> try contradiction
    case unknown =>
      simp only [classifyPayment,bind,Except.bind,pure,Except.pure,throw,throwThe,
        MonadExceptOf.throw] at cl
      repeat' first | contradiction | split at cl
    case cash holder s =>
      subst y
      simp only [classifyPayment,bind,Except.bind,pure,Except.pure,throw,throwThe,
        MonadExceptOf.throw] at cl
      repeat' first | contradiction | split at cl
      cases Except.ok.inj cl
      obtain ⟨h,rfl⟩ := cash_facts he (Nat.pos_of_ne_zero (by assumption)) q
      rw [if_pos rfl]
      exact ⟨h,_,s,by assumption,rfl⟩
    case reimburse =>
      rw [if_neg dst]
      exact internal_facts he dst q cl ok
  case offsetApplied w n =>
    simp only [classifyOffset,bind,Except.bind,pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw] at cl
    generalize q : qualify p (priorHistory t b e) b e = d at cl
    repeat' first | contradiction | split at cl
    cases Except.ok.inj cl
    simp only [qualify,he] at q
    split at q
    · contradiction
    next obliged =>
      have owes : (debt (priorHistory t b e) p).debtor w = some true := by simpa using obliged
      cases hp : p.offsetBy <;> rw [hp] at q <;> try contradiction
      all_goals
        cases q
        exact ⟨⟨Nat.pos_of_ne_zero (by assumption),Nat.le_of_not_gt (by assumption),
          owes,by simp [hp]⟩,_,by rw [signer,hp];rfl⟩

theorem guard_iff (row : Timeline.GoodAt t b.events e) :
    Guard t p b e ↔ ∃ v, step t (qualify p) b e = .ok v := by
  refine ⟨guard_next row,?_⟩
  rintro ⟨v,ok⟩
  obtain ⟨_,f,hc,hf,_⟩ := step_ok ok
  have test := posted hc hf

  unfold Posted at test
  cases he : e.fact <;> simp only [Guard,he] at test ⊢ <;> try trivial
  · split at test
    · rw [if_pos (by assumption)]; exact test.1
    · rw [if_neg (by assumption)]
      obtain ⟨a,c,_,q,_⟩ := test
      exact ⟨a,c,q⟩
  · exact test.1

end Mixed.B
