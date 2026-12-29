import Model
set_option autoImplicit false
namespace Life.Model




inductive Steps (t : Terms) (q : Ledger.Qualifier) :
    Ledger.Book → List Event → Ledger.Book → Prop where
  | done (b) : Steps t q b [] b
  | next {u v w e xs} : Ledger.step t q u e = .ok v →
      Steps t q v xs w → Steps t q u (e :: xs) w

theorem steps_iff (t : Terms) (q : Ledger.Qualifier) (u w : Ledger.Book) (xs : List Event) :
    Steps t q u xs w ↔ Ledger.run t q u xs = .ok w := by
  constructor
  · intro h
    induction h with
    | done => rfl
    | next h _ ih => rw [Ledger.run,h]; exact ih
  · induction xs generalizing u with
    | nil =>
      intro e
      cases Except.ok.inj e
      exact .done _
    | cons e es ih =>
      rw [Ledger.run]
      split
      · intro h; contradiction
      · intro h; exact .next (by assumption) (ih _ h)

def Admissible (i : Input) : Prop :=
  let h := Timeline.project i.raw
  let p := i.rules
  Timeline.Valid i.raw.terms i.raw.events ∧ visible i.raw ≠ [] ∧ observed i = true ∧
    markFaults h.terms p h.events = none ∧ transferFault (debt h p) = none ∧ Ledger.checkSlice h (some h.asOf) = none ∧
    ∃ b v c, Steps h.terms (qualify p) (.initial h.terms) h.events b ∧
      Surety.validate h (facts h p b true) = .ok v ∧
      inspect h p (Surety.report h (facts h p b true) v) = .ok c

structure Derivation (i : Input) (a : Answer) : Prop where
  prepared : Timeline.prepare i.raw = .ok a.h
  complete : observed i = true
  reading : a.rules = i.rules
  marks : markFaults a.h.terms a.rules a.h.events = none
  validB : transferFault a.transfer = none
  money : Ledger.evaluate a.h (ledger a.h a.rules) = .ok a.book
  cover : Surety.evaluate a.h (facts a.h a.rules a.book true) = .ok a.security
  call : inspect a.h a.rules a.security = .ok a.call

theorem graph (i : Input) (a : Answer) : evaluate i = .ok a ↔ Derivation i a := by
  constructor
  · intro h
    unfold evaluate at h
    split at h
    · contradiction
    split at h
    · unfold onSlice at h
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · contradiction
      cases Except.ok.inj h
      exact ⟨by assumption, by assumption, rfl, by assumption, by assumption, by assumption,
        by assumption, by assumption⟩
    · contradiction
  · intro d
    simp only [evaluate,d.prepared,d.complete,↓reduceIte,← d.reading,onSlice,d.marks,
      show transferFault (debt a.h a.rules) = none from d.validB,d.money,d.cover,d.call]

theorem exists_unique (i : Input) : Admissible i ↔
    ∃ a, Derivation i a ∧ ∀ a', Derivation i a' → a' = a := by
  constructor
  · rintro ⟨va,ne,obs,mk,bt,gate,b,v,c,steps,vc,ic⟩
    let h := Timeline.project i.raw
    let a : Answer := ⟨h,i.rules,b,Surety.report h (facts h i.rules b true) v,c⟩
    have der : Derivation i a := by
      refine ⟨(Timeline.prepare_iff _ _).mpr ⟨va,ne,rfl⟩,obs,rfl,mk,bt,?_,?_,ic⟩
      · change Ledger.evaluate (Timeline.project i.raw) (ledger _ _) = .ok b
        unfold Ledger.evaluate ledger
        rw [gate]
        exact (steps_iff _ _ _ _ _).mp steps
      · change Surety.evaluate (Timeline.project i.raw) (facts _ _ _ _) = _
        unfold Surety.evaluate
        rw [vc]
    exact ⟨a,der,fun x dx =>
      Except.ok.inj (((graph i x).mpr dx).symm.trans ((graph i a).mpr der))⟩
  · rintro ⟨a,d,_⟩
    obtain ⟨va,ne,eq⟩ := (Timeline.prepare_iff _ _).mp d.prepared
    obtain ⟨v,hv,ev⟩ := Surety.evaluated d.cover
    have gate : Ledger.checkSlice a.h (some a.h.asOf) = none := by
      have e := d.money
      unfold Ledger.evaluate ledger at e
      split at e
      · contradiction
      · assumption
    unfold Admissible
    simp only [eq,← d.reading]
    refine ⟨va,ne,d.complete,d.marks,d.validB,gate,a.book,v,a.call,?_,hv,?_⟩
    · exact (steps_iff _ _ _ _ _).mpr (Ledger.evaluate_run d.money)
    · rw [← ev]; exact d.call

theorem success_iff (i : Input) :
    (∃ a, evaluate i = .ok a) ↔ Admissible i := by
  rw [exists_unique]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(graph _ _).mp ha, fun x hx =>
      Except.ok.inj (((graph i x).mpr hx).symm.trans ha)⟩
  · rintro ⟨a,d,_⟩; exact ⟨a,(graph _ _).mpr d⟩

theorem noIncomplete {i : Input} (lack : observed i = false) :
    ∃ err, evaluate i = .error err := by
  cases h : evaluate i with
  | error e => exact ⟨e,rfl⟩
  | ok a => have bad := ((graph i a).mp h).complete; rw [lack] at bad; contradiction

theorem noFuture {i : Input} {a : Answer} (ok : evaluate i = .ok a)
    (extra : List Event) (future : ∀ e ∈ extra, i.raw.asOf < e.day)
    (valid : Timeline.Valid i.raw.terms (i.raw.events ++ extra)) :
    evaluate {i with raw := {i.raw with events := i.raw.events ++ extra}} = .ok a := by
  have d := (graph i a).mp ok
  exact (graph _ _).mpr {d with prepared := Timeline.future_extension d.prepared extra future valid}

theorem whole {i : Input} {a : Answer} (d : Derivation i a) :
    Timeline.Canonical a.h ∧ a.book.terms = a.h.terms ∧ a.book.events = a.h.events ∧
    a.transfer.terms = a.h.terms ∧ a.transfer.asOf = i.raw.asOf ∧
    a.book.remaining + (a.book.creditedBy .original + a.book.creditedBy .incoming +
      a.spent + a.book.offset) = i.raw.terms.principal ∧
    a.book.credited + a.book.excess = a.book.cash + a.book.offset ∧
    Ledger.Once a.book ∧ Ledger.WithinCost a.book := by
  obtain ⟨sound,trace⟩ := Ledger.evaluate_sound d.money
  have eq := ((Timeline.prepare_iff _ _).mp d.prepared).2.2
  refine ⟨Timeline.prepared d.prepared,Ledger.fixed_terms d.money,trace,rfl,?_,?_,
    (Ledger.balance d.money).2.1,sound.once,sound.within⟩
  · change a.h.asOf = i.raw.asOf; rw [← eq]; rfl
  · unfold Answer.spent
    rw [← Ledger.by_role, sound.balance.allocation, ← eq]; rfl

theorem activation {h : History} {p : Rules} (yes : (debt h p).active = some true) :
    ∃ pact x, (debt h p).evidence.pacts.head? = some pact ∧ x ∈ h.events ∧
      x.debt = h.terms.debt ∧ x.day ≤ h.asOf ∧
      ((∃ s o, x.fact = .agreed .creditorAndIncoming s o) ∨ (∃ d, x.fact = .noticeReceived d)) ∧
      change (debt h p) = .effective pact.src.id x.id (debt h p).exited := by
  obtain ⟨x,hx,hd,ht,hm,kind⟩ := Transfer.activeSource h (params p h.asOf) yes
  have pact : ∃ a, (debt h p).evidence.pacts.head? = some a := by
    obtain ⟨_,⟨a,ha,_⟩ | ⟨_,a,ha,_⟩⟩ := (Transfer.activeIff _).mp yes <;> exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := pact
  refine ⟨a,x,ha,hx,hd,ht,kind,?_⟩
  change (debt h p).activation? = some (Transfer.mark x) at hm
  simp only [change,yes,ha,hm,Transfer.mark]

theorem unknownLeft (r : Transfer.Result) (ag k : EventId) (left : Option Bool)
    (eff : change r = .effective ag k left) : r.active = some true ∧ left = r.exited := by
  unfold change at eff
  split at eff <;> try contradiction
  split at eff <;> try contradiction
  cases eff
  exact ⟨by assumption,rfl⟩

theorem noSubstitution {i : Input} {a : Answer} (d : Derivation i a)
    (yes : a.security.incoming.cover.value = some true) :
    a.transfer.incoming = some true ∧ ∃ s ag k e, a.security.contract = some s ∧
      change a.transfer = .effective ag k a.transfer.exited ∧ e ∈ i.raw.events ∧
      e.day ≤ i.raw.asOf ∧ e.fact = .coverageConsent s.issued.id ag i.raw.terms.incoming := by
  obtain ⟨_,s,ag,k,left,e,hs,he,_,_,em,ef⟩ := Surety.noSubstitution d.cover yes
  obtain ⟨active,eq⟩ := unknownLeft a.transfer ag k left he
  have raw := (Timeline.prepared_mem d.prepared e).mp (List.mem_filter.mp em).1
  refine ⟨active,s,ag,k,e,hs,?_,raw.1,raw.2.2,?_⟩
  · rw [← eq]; exact he
  · rw [ef, ← ((Timeline.prepare_iff _ _).mp d.prepared).2.2]; rfl

theorem bounded {i : Input} {a : Answer} (d : Derivation i a)
    {x : Surety.Position} (atSide : x = a.security.original ∨ x = a.security.incoming)
    {m : Money} (got : x.maximum = some m) (pos : 0 < m) :
    x.cover.value = some true ∧ m ≤ a.book.remaining ∧
    ∃ s, a.security.contract = some s ∧ m + a.spent ≤ s.limit := by
  obtain ⟨yes,s,u,r,_,hs,hu,hr,_,_,le,lim⟩ := Surety.callBound d.cover atSide got pos
  cases Option.some.inj hu
  cases Option.some.inj hr
  exact ⟨yes,le,s,hs,lim⟩

theorem jointZero {i : Input} {a : Answer} (d : Derivation i a) (zero : a.book.remaining = 0) :
    a.original.ceiling = some 0 ∧ a.incoming.ceiling = some 0 ∧
    a.security.original.covered = some 0 ∧ a.security.incoming.covered = some 0 := by
  obtain ⟨v,_,hv⟩ := Surety.evaluated d.cover
  simp [Answer.original,Answer.incoming,liability,hv,Surety.report,Surety.position,
    Surety.covered,facts,zero]

theorem cutAt (xs ys : List Event) (e : Event) (fresh : ∀ x ∈ xs, x.id ≠ e.id) :
    (xs ++ e :: ys).takeWhile (fun x => x.id != e.id) = xs := by
  induction xs with
  | nil => simp [List.takeWhile]
  | cons x xs ih =>
    have ne := fresh x (by simp)
    have tail := ih (fun z m => fresh z (by simp [m]))
    have ok : (x.id != e.id) = true := by simp [ne]
    simp [List.takeWhile, ok, tail]

theorem causal {i : Input} {a : Answer} (d : Derivation i a)
    {xs ys : List Event} {e : Event} (atRow : a.h.events = xs ++ e :: ys)
    (nonopening : e.fact ≠ .opened) :
    prior a.h e = ⟨a.h.terms,e.day,xs⟩ ∧ Timeline.Canonical (prior a.h e) ∧
    (∀ x ∈ xs, before x e = true) ∧
    ∃ u v, Ledger.run a.h.terms (qualify a.rules) (.initial a.h.terms) xs = .ok u ∧
      Ledger.priorHistory a.h.terms u e = prior a.h e ∧
      Ledger.step a.h.terms (qualify a.rules) u e = .ok v ∧
      Ledger.run a.h.terms (qualify a.rules) v ys = .ok a.book := by
  have valid := (Timeline.prepared d.prepared).valid
  have row := valid.atRow xs e ys atRow
  have eq : prior a.h e = ⟨a.h.terms,e.day,xs⟩ := by
    unfold prior; rw [atRow,cutAt _ _ _ row.fresh]
  obtain ⟨u,v,hu,eu,hv,hb⟩ := Ledger.split_at_event d.money atRow
  refine ⟨eq,?_,row.ordered,u,v,hu,?_,hv,hb⟩
  · rw [eq]
    exact ⟨valid.initial atRow (mt row.start.mpr nonopening),
      fun x hx => Timeline.before_le (row.ordered x hx)⟩
  · rw [Ledger.priorHistory,eq,eu]

theorem prefixBalance {i : Input} {a : Answer} (d : Derivation i a)
    {xs ys : List Event} {e : Event} (atRow : a.h.events = xs ++ e :: ys)
    (nonopening : e.fact ≠ .opened) {u : Ledger.Book}
    (ok : Ledger.evaluate (prior a.h e) (ledger (prior a.h e) a.rules) = .ok u) :
    u.events = xs ∧ a.book.remaining ≤ u.remaining ∧
    (u.remaining = 0 → a.book.remaining = 0) ∧
    ∃ extra, a.book.entries = u.entries ++ extra := by
  have eq := (causal d atRow nonopening).1
  have mono := Ledger.monotone (h := prior a.h e) (k := a.h) (more := e :: ys)
    (q := qualify a.rules) rfl (by rw [eq]; exact atRow) ok d.money
  exact ⟨by rw [(Ledger.evaluate_sound ok).2,eq],mono⟩

end Life.Model
