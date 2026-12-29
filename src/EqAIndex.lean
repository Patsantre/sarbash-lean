import EqAOld

set_option autoImplicit false
namespace Compare.A
open Life Life.Transfer
open Obligations.Surety (Moment)


structure Links (t : Terms) (e : Evidence) : Prop where
  oneC : e.consents.get? 1 = none
  oneA : e.pacts.get? 1 = none
  oneV : e.declines.get? 1 = none
  oneS : (e.sentTo t.creditor).get? 1 = none
  pact : ∀ a ∈ e.pacts, e.checkPact a = none
  dispatch : ∀ d ∈ e.dispatches, e.checkDispatch t d = none
  refusal : ∀ v ∈ e.declines, e.checkDecline v = none

private theorem alt (x y : Option Fault) : (x <|> y) = none ↔ x = none ∧ y = none := by
  cases x <;> simp

private theorem unmapped {α : Type} (f : α → Fault) (x : Option α) :
    x.map f = none ↔ x = none := by cases x <;> simp

private theorem noMatch {α : Type} {f : α → Option Fault} {xs : List α}
    (h : xs.findSome? f = none) : ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.findSome?] at h
    cases t : f a with
    | some b => simp [t] at h
    | none =>
      rw [t] at h
      intro x m
      rcases List.mem_cons.mp m with rfl | hx
      · exact t
      exact ih h x hx

theorem links (t : Terms) (e : Evidence) (h : e.error? t = none) : Links t e := by
  unfold Evidence.error? at h
  split at h
  · contradiction
  simp only [alt,unmapped] at h
  obtain ⟨_,c,a,v,s,_,_,p,d,_,r⟩ := h
  exact ⟨c,a,v,s,noMatch p,noMatch d,noMatch r⟩

theorem one {α : Type} (l : List α) (h : l.get? 1 = none) :
    l = [] ∨ ∃ x, l = [x] := by
  cases l with
  | nil => exact Or.inl rfl
  | cons x xs =>
    cases xs
    · exact Or.inr ⟨x,rfl⟩
    contradiction

theorem hdMem {α : Type} {x : α} {l : List α} (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => contradiction
  | cons a l => cases h; exact .head ..

theorem pact_src (x : Event) (a : Pact) :
    pactOf x = some a ↔ a.src = mark x ∧ x.fact = .agreed a.route a.subsidiary a.offered := by
  cases a
  cases h : x.fact <;> simp [pactOf,h,eq_comm]

theorem pact_iff (h : History) (a : Pact) :
    a ∈ (events h).pacts ↔ ∃ x ∈ h.events, x.debt = h.terms.debt ∧ x.day ≤ h.asOf ∧
      a.src = mark x ∧ x.fact = .agreed a.route a.subsidiary a.offered := by
  change a ∈ (visible h).filterMap pactOf ↔ _
  simp only [sourceIff,pact_src]

theorem openings (h : History) (c : Timeline.Canonical h) :
    ∃ x rest, h.events = x :: rest ∧ x.fact = .opened ∧
      (events h).openings.head? = some (mark x) := by
  obtain ⟨x,r,hx,fx,_⟩ := c.valid.opened
  refine ⟨x,r,hx,fx,?_⟩
  change ((visible h).filterMap openingOf).head? = _
  rw [visible_all c,hx,List.filterMap]
  simp [openingOf,fx]

theorem after_open (h : History) (c : Timeline.Canonical h)
    {x : Event} {rest : List Event} (first : h.events = x :: rest)
    (a : Pact) (ha : a ∈ (events h).pacts) : (atEvent x).before (stamp a.src) = true := by
  obtain ⟨y,m,_,_,pact,f⟩ := (pact_iff h a).mp ha
  rw [first] at m
  rcases List.mem_cons.mp m with rfl | m
  · have start := (c.valid.atRow [] y rest first).start.mpr rfl
    rw [start] at f
    contradiction
  obtain ⟨l,r,m⟩ := split_mem m
  have g := c.valid.atRow (x :: l) y r (by rw [first,m]; rfl)
  rw [pact]
  exact (event_order _ _).trans (g.ordered x (.head ..))


structure Window (t : Terms) (e : Evidence) (q : Moment) : Prop where
  dist : Timeline.Distinct t
  started : e.openings.isEmpty = false
  signed : ∀ a ∈ e.pacts, q.before (stamp a.src) = false
  received : ∀ r ∈ e.receipts, q.before (stamp r.src) = false
  refused : ∀ v ∈ e.declines, q.before (stamp v.src) = false
  related : ∀ d ∈ e.dispatches, ∀ r ∈ e.receipts, r.dispatch = d.src.id →
    d.src.precedes r.src = true

theorem window (h : History) (c : Timeline.Canonical h) (q : Moment)
    (seen : ∀ x ∈ h.events, q.before (atEvent x) = false) : Window h.terms (events h) q := by
  refine ⟨c.valid.distinct,?_,?_,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,m⟩ := openings h c
    exact (nonemptyIff _).mpr ⟨_,hdMem m⟩
  · intro a ha
    obtain ⟨x,m,_,_,s,_⟩ := (pact_iff h a).mp ha
    rw [s]; exact seen x m
  · intro r hr
    obtain ⟨x,m,_,_,s⟩ := (sourceIff h receiptOf r).mp hr
    rw [((receiptIff _ _).mp s).1]; exact seen x m
  · intro v hv
    obtain ⟨x,m,_,_,s⟩ := (sourceIff h declineOf v).mp hv
    rw [((declineIff _ _).mp s).1]; exact seen x m
  · intro d hd r hr same
    obtain ⟨x,mx,_,_,xd⟩ := (sourceIff h dispatchOf d).mp hd
    obtain ⟨y,my,_,_,yr⟩ := (sourceIff h receiptOf r).mp hr
    obtain ⟨sx,_⟩ := (dispatchIff _ _).mp xd
    obtain ⟨sy,fy⟩ := (receiptIff _ _).mp yr
    obtain ⟨p,mp,id,lt,_⟩ := c.valid.resolve my (r := ⟨r.dispatch,.notice⟩)
      (by rw [fy]; exact .head ..)
    have eq := c.valid.unique mp mx (id.trans (same.trans (congrArg Mark.id sx)))
    rw [sx,sy,beforeMark,← eq]
    exact lt

theorem reverse_stamp {x y : Mark} (lt : x.precedes y = true) :
    (stamp y).before (stamp x) = false := by
  rw [stamp_order]
  simp [Mark.precedes,Day] at lt ⊢
  omega

theorem agreement_link {e : Evidence} {a : Pact} (single : e.pacts = [a])
    {m : Mark} {id : Nat} (l : e.link m id = true) :
    id = a.src.id ∧ a.src.precedes m = true := by
  simp [Evidence.link,single] at l
  exact ⟨l.1.symm,l.2⟩

theorem decline_sync {t : Terms} {e : Evidence} {a : Pact} {q : Moment}
    (w : Window t e q) (g : Links t e) (single : e.pacts = [a]) :
    (∀ u, objection e = some u → u.before (stamp a.src) = false ∧ q.before u = false) ∧
    e.refusedFor a = (objection e).isSome ∧
    ((objection e).isSome = true → a.offered = true) := by
  rcases one _ g.oneV with no | ⟨v,yes⟩
  · simp [objection,Evidence.refusedFor,no,bind,Option.bind]
  have m : v ∈ e.declines := by rw [yes]; exact .head ..
  have h := g.refusal v m
  have linked : e.link v.src v.agreement = true := by
    unfold Evidence.checkDecline at h
    split at h
    · contradiction
    simpa using (by assumption : ¬ (!e.link v.src v.agreement) = true)
  obtain ⟨id,lt⟩ := agreement_link single linked
  have offer : a.offered = true := by
    simp [Evidence.checkDecline,linked,single] at h
    exact h.2
  cases eff : v.effective <;>
    simp [objection,yes,eff,Evidence.refusedFor,offer,id,lt,bind,Option.bind,
      reverse_stamp lt,w.refused v m]

private theorem filter_agree {α : Type} {l : List α} {p k : α → Bool}
    (eq : ∀ x ∈ l, p x = k x) : l.filter p = l.filter k := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons,eq x (.head ..),ih (fun a m => eq a (.tail _ m))]

theorem dispatch_sync {t : Terms} {e : Evidence} {a : Pact} {q : Moment}
    (w : Window t e q) (g : Links t e) (single : e.pacts = [a])
    {d : Dispatch} (sent : e.sentTo t.creditor = [d]) :
    a.src.precedes d.src = true ∧
    e.delivery a t.creditor = e.receipts.filter (fun m => m.dispatch == d.src.id) := by
  have mem : d ∈ e.sentTo t.creditor := by rw [sent]; exact .head ..
  have m := (List.mem_filter.mp mem).1
  have h := g.dispatch d m
  unfold Evidence.checkDispatch at h
  split at h
  · contradiction
  have linked : e.link d.src d.agreement = true := by
    simpa using (by assumption : ¬ (!e.link d.src d.agreement) = true)
  obtain ⟨id,lt⟩ := agreement_link single linked
  refine ⟨lt,?_⟩
  unfold Evidence.delivery
  rw [sent]
  apply filter_agree
  intro r mr
  by_cases eq : r.dispatch = d.src.id
  · simp [id,lt,w.related d m r mr eq,eq]
  · apply Bool.eq_iff_iff.mpr
    simp [id,lt,eq,Ne.symm eq]

theorem letter_sync {t : Terms} {e : Evidence} {a : Pact} {q : Moment}
    (w : Window t e q) (g : Links t e) (single : e.pacts = [a]) :
    (∀ z, letter t e = some z → z.1.before (stamp a.src) = false ∧
      z.2.before z.1 = false ∧ q.before z.2 = false) ∧
    (letter t e).map Prod.snd = ((e.delivery a t.creditor).head?.map (stamp ∘ Transfer.Receipt.src)) ∧
    ((e.sentTo t.creditor).isEmpty = true → letter t e = none) := by
  rcases one _ g.oneS with no | ⟨d,yes⟩
  · have nf (l : List Transfer.Receipt) : l.filter (fun _ => false) = [] := by
      induction l with
      | nil => rfl
      | cons _ _ ih => exact ih
    simp [letter,no,Evidence.delivery,Option.bind,bind,nf]
  obtain ⟨lt,same⟩ := dispatch_sync w g single yes
  have md : d ∈ e.sentTo t.creditor := by rw [yes]; exact .head ..
  rw [same]
  cases r : (e.receipts.filter (fun m => m.dispatch == d.src.id)).head? with
  | none => simp [letter,yes,r,Option.bind,bind]
  | some u =>
    obtain ⟨m,link⟩ := List.mem_filter.mp (hdMem r)
    have du := w.related d (List.mem_filter.mp md).1 u m ((beq_iff_eq _ _).mp link)
    simp [letter,yes,r,Option.bind,bind,pure,reverse_stamp lt,reverse_stamp du,w.received u m,
      Function.comp_def,List.isEmpty]

end Compare.A
