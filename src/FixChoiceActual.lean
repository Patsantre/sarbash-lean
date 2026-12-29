import FixChoiceRows



set_option autoImplicit false
namespace Revision.ProposalCheck
open Life Life.Ledger Mixed

variable {i : Input} {a : Answer} {j : EventId} {q : Path} {o : Offer}
         {z : Model.Answer} {d : Evidence} {p : Model.Rules} {b v : Accounts}


private theorem mark_of {e : Event} {r : Payment} (auth : authorize z d p e = .ok r) :
    ∃ m, marks p e = [m] ∧ r.source = m.source ∧ r.path = m.path ∧
      ∀ t, confirmed z d m.source = some t → t = m.path := by
  simp only [authorize,bind,Except.bind,pure,Except.pure] at auth
  split at auth
  case h_2 => contradiction
  next m hm =>
    repeat' first | contradiction | split at auth
    rename_i agree
    cases Except.ok.inj auth
    refine ⟨_,hm,rfl,rfl,?_⟩
    intro t h
    simpa [h,Option.any] using agree



private theorem settled {es : List Event} (lim : ∀ k, (b k).paid ≤ capacity z k)
    (ok : settle z d p b es = .ok v) :
    (∀ m ∈ es.bind (marks p), (v m.source).chosen = some m.path ∧
      ∀ t, confirmed z d m.source = some t → t = m.path) ∧
    (∀ k t, (v k).chosen = some t → (b k).chosen = some t ∨
      ∃ m ∈ es.bind (marks p), m.source = k ∧ m.path = t) := by
  induction es generalizing b with
  | nil =>
    cases Except.ok.inj ok
    exact ⟨fun _ h => False.elim (List.not_mem_nil _ h), fun _ _ h => Or.inl h⟩
  | cons e es ih =>
    rw [settle] at ok
    split at ok
    · contradiction
    next r auth =>
      split at ok
      · contradiction
      next w step =>
        have lim' := (step_safe lim step).limit
        obtain ⟨fromRow,fromLock⟩ := ih lim' ok
        obtain ⟨m,hm,src,path,permit⟩ := mark_of auth
        have rowsEq : (e :: es).bind (marks p) = m :: es.bind (marks p) := by
          change marks p e ++ es.bind (marks p) = _
          rw [hm]; rfl
        rw [rowsEq]
        unfold applyPayment at step
        split at step
        · contradiction
        next new post =>
          cases Except.ok.inj step
          obtain ⟨_,_,_,eq⟩ := post_exact.mp post
          subst new
          constructor
          · intro x mem
            rcases List.mem_cons.mp mem with rfl|tail
            · exact ⟨(settle_safe lim' ok).locked _ _ (by simp [src,path]), permit⟩
            exact fromRow _ tail
          · intro k t h
            rcases fromLock _ _ h with head | ⟨x,mem,source,choice⟩
            · by_cases e : k = m.source
              · simp only [src,path,e,↓reduceIte,Option.some.injEq] at head
                exact Or.inr ⟨_,List.mem_cons_self ..,e.symm,head⟩
              · exact Or.inl (by simpa [src,e] using head)
            · exact Or.inr ⟨x,List.mem_cons_of_mem _ mem,source,choice⟩

theorem receipt_list (ok : evaluate i = .ok a) :
    a.receipts = (returns i).bind (marks i.story.rules) := by
  unfold evaluate at ok
  split at ok
  · contradiction
  dsimp only at ok
  repeat' first | contradiction | split at ok
  cases Except.ok.inj ok
  rfl

theorem receipt_locks (ok : evaluate i = .ok a) {m : Model.Recourse} (mem : m ∈ a.receipts) :
    (a.accounts m.source).chosen = some m.path ∧
      ∀ t, confirmed a.principal a.evidence m.source = some t → t = m.path := by
  rw [receipt_list ok] at mem
  rw [(accepted ok).2.2.2.2]
  exact (settled (b := fun _ => {}) (fun _ => Nat.zero_le _) (accepted ok).2.2.1).1 m mem

theorem locked_iff (ok : evaluate i = .ok a) :
    (a.accounts j).chosen = some q ↔ ∃ m ∈ a.receipts, m.source = j ∧ m.path = q := by
  constructor
  · intro h
    rw [receipt_list ok]
    exact ((settled (b := fun _ => {}) (fun _ => Nat.zero_le _) (accepted ok).2.2.1).2 _ _ h).resolve_left
      (by simp)
  · rintro ⟨m,mem,rfl,rfl⟩
    exact (receipt_locks ok mem).1

theorem honored (ok : evaluate i = .ok a)
    (h : confirmed a.principal a.evidence j = some q) : a.choice j = some q := by
  cases e : (a.accounts j).chosen with
  | none => simp [Answer.choice,e,h]
  | some t =>
    obtain ⟨m,mem,rfl,rfl⟩ := (locked_iff ok).mp e
    rw [(receipt_locks ok mem).2 _ h]
    simp [Answer.choice,e]

theorem confirmed_of (sel : a.evidence.select j .excess = some q)
    (g : Grounded a ⟨j,.excess,q⟩) :
    confirmed a.principal a.evidence j = some q := by
  obtain ⟨k,l,c,hit,cand,s⟩ := g
  dsimp only at k hit cand s
  simp [confirmed,proposal,sel,k,hit,cand,s]
  rfl




theorem agrees_of (ok : evaluate i = .ok a) (sel : a.evidence.select o.source o.pool = some o.path)
    (g : Grounded a o) : Agrees a o := by
  rcases o with ⟨j,k,q⟩
  cases k with
  | excess =>
    intro m mem source _
    dsimp only at source
    subst j
    exact ((receipt_locks ok mem).2 q (confirmed_of sel g)).symm
  | credited =>
    obtain ⟨k,l,c,_,cand,_⟩ := g
    dsimp only at k cand
    have ne : q ≠ .repeatRegress := by intro h; subst q; contradiction
    simp [candidate,ne,E.answer (accepted ok).1] at cand
    have ag := ((E.query_iff (E.calculated (accepted ok).1).sound.balance).mp cand).2.1
    intro r paid rk
    exact ag r paid (rk.trans k.symm)



theorem credit_iff (ok : evaluate i = .ok a) :
    Grounded a ⟨j,.credited,q⟩ ↔
      E.Candidate (principalInput i.story).rules
        (E.allowed i.evidence.facts a.principal.book) a.principal.book j .credited q ∧
      E.Agrees a.principal.book j q := by
  have state := E.calculated (accepted ok).1
  by_cases k : q.pool = .credited
  · have ne : q ≠ .repeatRegress := by intro h; subst q; contradiction
    simp only [Grounded, E.Candidate, E.allowed, candidate, Evidence.status, ne,
      beq_iff_eq, ↓reduceIte, E.answer (accepted ok).1, (accepted ok).2.2.2.2]
    constructor
    · rintro ⟨pool,l,c,hit,pass,status⟩
      obtain ⟨src,ag,_⟩ := (E.query_iff state.sound.balance).mp pass
      exact ⟨⟨pool,⟨l,hit,status⟩,_,_,_,src⟩,ag⟩
    · rintro ⟨⟨pool,⟨l,hit,status⟩,y,t,n,src⟩,ag⟩
      exact ⟨pool,l,_,hit,E.alternative state src ag,status⟩
  · simp [Grounded,E.Candidate,k]

private theorem candidate_id (ok : evaluate i = .ok a) {c : Claim}
    (cand : candidate a.principal j q = .ok c) : c.source = j ∧ c.path = q := by
  have bal := (E.calculated (accepted ok).1).sound.balance
  unfold candidate at cand
  split at cand
  · split at cand
    · contradiction
    split at cand
    · obtain ⟨_,_,_,_,_,s,p,_⟩ := (E.ledger_iff bal).mp cand
      exact ⟨s,p⟩
    contradiction
  rw [E.answer (accepted ok).1] at cand
  obtain ⟨_,_,_,s,p,_⟩ := (E.query_iff bal).mp cand
  exact ⟨s,p⟩



theorem explained (ok : evaluate i = .ok a)
    (sel : a.evidence.select o.source o.pool = some o.path) (g : Grounded a o) :
    let x := a.explain o.source o.path
    x.proposed = some o.path ∧ x.problem = none ∧ x.chosen = some o.path ∧
      ∃ c t, x.finding = .title c t ∧ c.source = o.source ∧ c.path = o.path := by
  rcases o with ⟨j,k,q⟩
  dsimp only at sel ⊢
  obtain ⟨pool,l,c,hit,cand,s⟩ := g
  dsimp only at pool hit cand s
  have id := candidate_id ok cand
  cases k with
  | credited =>
    have ne : q ≠ .repeatRegress := by intro h; subst q; contradiction
    simp [Evidence.status,ne] at s
    have h := (Model.graph ..).mp (accepted ok).1
    simp [candidate,ne,E.answer (accepted ok).1] at cand
    simp only [Answer.explain,pool,sel,Answer.review,E.assess,h.reading,cand,hit,
      Option.map,Option.getD,s,beq_self_eq_true,↓reduceIte]
    simp [id]
  | excess =>
    have claim : proposal a.principal a.evidence j = .ok (some q) := by
      simp [proposal,sel,pool,hit,cand,s]
    have active := honored ok (q := q) (j := j) (by rw [confirmed,claim]; rfl)
    simp [Answer.explain,pool,sel,claim,active,Answer.review,cand,hit,Option.any,
      result,s,id]



def Submitted (a : Answer) (k : Pool) : Prop :=
  ∀ j q, a.evidence.select j k = some q → Grounded a ⟨j,k,q⟩

variable {s : Request}

theorem select_eq (ok : evaluate s.input = .ok a) :
    a.evidence.select = select s.offers := by
  rw [(accepted ok).2.2.2.2]
  rfl

theorem submitted_iff (ok : evaluate s.input = .ok a) :
    Valid s.offers a ↔ Unique s.offers ∧ Submitted a .credited ∧ Submitted a .excess := by
  constructor
  · rintro ⟨u,h⟩
    have sub (k : Pool) : Submitted a k := by
      intro j q sel
      rw [select_eq ok] at sel
      exact (h _ (origin sel)).1
    exact ⟨u,sub _,sub _⟩
  · rintro ⟨u,credit,extra⟩
    refine ⟨u,?_⟩
    intro o m
    have sel : a.evidence.select o.source o.pool = some o.path := by
      rw [select_eq ok]
      exact unique_iff.mp u _ m
    have sub (k : Pool) : Submitted a k := by cases k <;> assumption
    have g := sub o.pool _ _ sel
    exact ⟨g,agrees_of ok sel g⟩

theorem chosen_entry (ok : evaluate s.input = .ok a) (valid : Valid s.offers a)
    (m : o ∈ s.offers) :
    let x := a.explain o.source o.path
    x.proposed = some o.path ∧ x.problem = none ∧ x.chosen = some o.path ∧
      ∃ c t, x.finding = .title c t ∧ c.source = o.source ∧ c.path = o.path := by
  apply explained ok _ (valid.2 _ m).1
  rw [select_eq ok]
  exact unique_iff.mp valid.1 _ m

end Revision.ProposalCheck
