import Dogma.OffsetMatureJournal

set_option autoImplicit false

namespace Dogma.Offset.Register.Audit.Catalog.Maturity



theorem permits (s p v es d x z ds) :
    (∃ rows, review s p v es d = .ok rows ∧ (x, some (z, ds)) ∈ rows) ↔
      Checked s es d ∧ (through es d).all (sufficient s p) = true ∧
      Dates.Roles.Valid (basis s) (register s) (common s.entries s.bar) (es.map action) d ∧
      s.bar.statute.allows x.1 = true ∧ s.bar.agreement.allows x.2 = true ∧
      Retains (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p) {}
        ((through es d).map action) z ∧
      ds = explain (omitted s p es d) (Detail.explainRows (.grounded (docs s))
        (book s v x) (Dates.Roles.runPolicy p) {} ((through es d).map action)) := by
  rw [← cut]
  have both := Dates.Roles.permits (basis s) (.grounded (docs s)) (register s) p v
    (common s.entries s.bar) (es.map action) d x z
  constructor
  · rintro ⟨rows, ok, mem⟩
    obtain ⟨a, b, rs, h, rfl⟩ := (accepted ..).mp ok
    obtain ⟨notes, hit, rfl⟩ := (displayed ..).mp mem
    obtain ⟨valid, l, c, r, rfl⟩ := (both notes).mp ⟨rs, h, hit⟩
    exact ⟨a, b, valid, l, c, r, rfl⟩
  rintro ⟨a, b, valid, l, c, r, rfl⟩
  obtain ⟨rs, h, hit⟩ := (both _).mpr ⟨valid, l, c, r, rfl⟩
  exact ⟨_, (accepted ..).mpr ⟨a, b, rs, h, rfl⟩, (displayed ..).mpr ⟨_, hit, rfl⟩⟩


theorem paper (s es d) (ok : Checked s es d) (e) (em : e ∈ through es d)
    (k who) (msg : e.what = .delivery k who) : verify s k = none := by
  cases h : verify s k with
  | none => rfl
  | some issue =>
    have logged (xs : List Event) (m : e ∈ xs) :
        (e.uid, issue) ∈ xs.filterMap (problems s) := by
      induction xs with
      | nil => contradiction
      | cons a rest ih =>
        rcases List.mem_cons.mp m with rfl | tail
        · simp [List.filterMap, problems, msg, h]
        cases u : problems s a <;> simp [List.filterMap, u, ih tail]
    have err := logged _ em
    rw [ok.2.2] at err
    contradiction



theorem omitted_iff (s p es d) (checked : Checked s es d) (e) (em : e ∈ through es d) :
    e.uid ∈ omitted s p es d ↔ Catalog.sufficient s p e = false := by
  rw [omitted, requests_iff]
  constructor
  · rintro ⟨u, m, bad, same⟩
    rwa [Trace.unique_id ((Trace.ordered_iff ..).mp checked.2.1) m em same] at bad
  exact fun bad => ⟨e, em, bad, rfl⟩



theorem omittedFacts (s p v es d rows) (ok : review s p v es d = .ok rows)
    (e) (em : e ∈ through es d) (k who c f) (msg : e.what = .delivery k who)
    (cp : s.copies k = some c) (fd : s.acts c.act = some f)
    (omit : e.uid ∈ omitted s p es d) :
    who = c.text.toParty ∧ addresses p.law (stamped f c e) = true ∧
    (query s.entries (id f.d.passive.b)).bind Entry.setting = none ∧
    ¬ Mature (initial p.law (stamped f c e) e.time) f.d.passive.term ∧
    unripe p.law f e.time = true ∧ f.canPrepay = false ∧ f.d.passive.permittedEarly = false := by
  obtain ⟨checked, data, _⟩ := (accepted ..).mp ok
  have no := (omitted_iff _ _ _ _ checked _ em).mp omit
  have pass := List.all_eq_true.mp data e em
  simp only [sufficient, no, Bool.or_false, bypass, msg, cp, fd, Option.bind,
    Option.any, Bool.and_eq_true, Bool.not_eq_true'] at pass
  have must := (Bool.eq_false_iff.mp no)
  rw [Ne, Catalog.sufficient_iff s p e k who c f msg cp fd] at must
  simp only [not_or] at must
  have absent : (query s.entries (id f.d.passive.b)).bind Entry.setting = none := by
    cases eq : (query s.entries (id f.d.passive.b)).bind Entry.setting with
    | none => rfl
    | some u => exact False.elim (must.2.2.1 ⟨setting u, congrArg (Option.map setting) eq⟩)
  exact ⟨by simpa using must.1, by simpa using must.2.1, absent, must.2.2.2,
    pass.1.1, pass.1.2, pass.2⟩

theorem atRow (s p v es d rows) (ok : review s p v es d = .ok rows)
    (x z e l y i a b n) (pos : AtRow s p v x es d z e l y) :
    l.action = .net i a b n ↔
      Dates.Roles.Claimed (basis s) (register s) p v (common s.entries s.bar)
        x y (action e) i a b n := by
  obtain ⟨_, _, _, h, _⟩ := (accepted ..).mp ok
  obtain ⟨inside, _, _, r⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ pos
  have fit := ((Dates.Roles.accepted ..).mp h).1.2.1 _ inside
  have hit := ((okRow ..).mp ((row_iff ..).mp r).2.1).1
  rw [← Dates.Roles.inspect_iff _ _ _ _ _ _ _ _ _ _ _ _ fit]
  change _ ↔ inspect (book s v x) _ y (action e) = some _
  rw [hit, Option.some.injEq]



theorem net_iff (s p v es d rows) (ok : review s p v es d = .ok rows)
    (x z e l y i a b n) (em : e ∈ through es d) (pos : AtRow s p v x es d z e l y) :
    l.action = .net i a b n ↔ Entitled s p v x e y i a b n := by
  rw [atRow _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ pos]
  obtain ⟨verified, _, _, h, _⟩ := (accepted ..).mp ok
  obtain ⟨inside, _⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ pos
  have fit := ((Dates.Roles.accepted ..).mp h).1.2.1 _ inside
  constructor
  · rintro ⟨k, who, cp, act, msg, copy, file, _, fa, fb, post⟩
    have ev := (delivery ..).mp msg
    obtain ⟨c, f, o, sc, sf, ck, _, txt, so, original⟩ :=
      (authentic ..).mp (paper _ _ _ verified _ em k who ev)
    simp [register, sc, sf] at copy
    subst cp
    simp [register, copyOf, sf, ck] at file
    subst act
    have no := (Mandate.authority _ _ _ _ _ _ _ _ _ _ post).2.2.2.1
    simp only [stamped, Veto.qualify, Bool.or_eq_false_iff] at no
    obtain ⟨sv, ref, aa, bb, vote, amount⟩ := post
    obtain ⟨u, _, deal, sent, time, dst, first, law⟩ := sv
    rw [(eventTime e).2.2] at deal
    rw [(eventTime e).2.1] at time vote
    simp only [Veto.qualify, no.2, Bool.or_false] at vote
    obtain ⟨yes, adm⟩ := (permission p.law f c e ck txt).mp vote
    change i = c.act at ref
    subst i
    exact ⟨k, who, c, f, o, ev, sc, rfl, sf, ck, txt, so, original, aa, bb,
      ⟨u, txt, deal, sent, time, dst, first, law⟩, fa, fb, no.2, yes, adm, amount⟩
  rintro ⟨k, who, c, f, _, msg, cp, rfl, fd, ck, txt, _, _, rfl, rfl, sv, fa, fb, ban, yes, adm, amount⟩
  have copy : (register s).copies k = some (copyOf f c) := by simp [register, cp, fd]
  have file : (register s).acts (copyOf f c).act = some (caseFile f) := by
    simp [register, copyOf, fd, ck]
  have ev := (delivery ..).mpr msg
  have sound := (fit _ _ _ _ ev copy file).2 sv.2.2.2.2.2.1
  refine ⟨k, who, _, _, ev, copy, file, sound, fa, fb, ?_⟩
  change Veto.reject _ _ (caseFile f).d.notice.what _ = false at ban
  simp only [Veto.qualify, ban, Bool.or_false]
  refine ⟨?_, rfl, rfl, rfl, ?_, amount⟩
  · obtain ⟨u, _, deal, sent, time, dst, first, law⟩ := sv
    rw [← (eventTime e).2.2] at deal
    rw [← (eventTime e).2.1] at time
    exact ⟨u, by simp [copyOf, caseFile, txt], deal, sent, time, dst, first, law⟩
  rw [(eventTime e).2.1]
  exact (permission p.law f c e ck txt).mpr ⟨yes, adm⟩

theorem completeAnswer (s p v es d rows) (ok : review s p v es d = .ok rows)
    (x z ds) (mem : (x, some (z, ds)) ∈ rows) (passed : z.failure = none)
    (e) (em : e ∈ through es d) :
    ∃ l ∈ z.lines, ∃ y, l.event = e.uid ∧ AtRow s p v x es d z e l y ∧
      ∀ i a b n, l.action = .net i a b n ↔ Entitled s p v x e y i a b n := by
  have path := ((permits ..).mp ⟨rows, ok, mem⟩).2.2.2.2.2.1
  simp only [Retains, passed] at path
  obtain ⟨l, y, r⟩ := walk path (action e) (List.mem_map_of_mem _ em)
  have pos : AtRow s p v x es d z e l y := by unfold AtRow; rw [cut]; exact r
  obtain ⟨_, lm, uid, _⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ pos
  exact ⟨l, lm, y, uid.symm.trans (eventTime e).1, pos,
    fun _ _ _ _ => net_iff _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ em pos⟩



theorem skipped (s p v es d rows) (ok : review s p v es d = .ok rows)
    (x z e l y) (em : e ∈ through es d) (pos : AtRow s p v x es d z e l y)
    (omit : e.uid ∈ omitted s p es d) (i a b n) : l.action ≠ .net i a b n := by
  intro net
  obtain ⟨k, who, c, f, _, msg, cp, rfl, fd, ck, txt, _, _, _, _, _, _, _, _, yes, adm, _⟩ :=
    (net_iff _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ em pos).mp net
  have facts := omittedFacts _ _ _ _ _ _ ok _ em _ _ _ _ msg cp fd omit
  have tooEarly : unripe p.law (caseFile f) e.time = true := facts.2.2.2.2.1
  have vote := (permission p.law f c e ck txt).mpr ⟨yes, adm⟩
  have impossible := verdict p.law (caseFile f) (copyOf f c) (action e) (by
    rw [(eventTime e).2.1]
    exact tooEarly)
  rw [(eventTime e).2.1] at impossible
  rw [impossible] at vote
  split at vote <;> contradiction



theorem debit (s p v es d rows) (ok : review s p v es d = .ok rows)
    (x z e l y i a b n) (em : e ∈ through es d) (pos : AtRow s p v x es d z e l y)
    (net : l.action = .net i a b n) :
    ∃ k who c f, e.what = .delivery k who ∧ s.copies k = some c ∧ c.act = i ∧
      s.acts i = some f ∧ a = serial f.d.active.b ∧ b = serial f.d.passive.b ∧ a ≠ b ∧
      Dated s p e c f ∧ 0 < n ∧ (apply y l.action).money = y.money ∧
      room (apply y l.action) (encode f.d.active) + n = room y (encode f.d.active) ∧
      room (apply y l.action) (encode f.d.passive) + n = room y (encode f.d.passive) := by
  obtain ⟨k, who, cu, fu, msg, cp, fd, sound, _, _, post⟩ :=
    (atRow _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ pos).mp net
  have ev := (delivery ..).mp msg
  obtain ⟨c, f, _, sc, sf, ck, _⟩ :=
    (authentic ..).mp (paper _ _ _ ((accepted ..).mp ok).1 _ em k who ev)
  simp [register, sc, sf] at cp
  subst cu
  simp [register, copyOf, sf, ck] at fd
  subst fu
  have no := (Mandate.authority _ _ _ _ _ _ _ _ _ _ post).2.2.2.1
  simp only [stamped, Veto.qualify, Bool.or_eq_false_iff] at no
  simp only [Veto.qualify, no.2, Bool.or_false] at post
  have effect := Dates.Roles.impact _ _ _ _ _ _ _ _ _ _ _ sound post
  obtain ⟨_, ref, aa, bb, _⟩ := post
  change i = c.act at ref
  have apart : a ≠ b := by rw [aa, bb]; exact (designated _ ck).2.2.2.1
  have terms := dates s p e c f y i a b n sound effect bb
  rw [net]
  exact ⟨k, who, c, f, ev, sc, ref.symm, ref.symm ▸ sf, aa, bb, apart, terms,
    effect.2.2.1, effect.2.2.2.1, effect.2.2.2.2.1, effect.2.2.2.2.2.1⟩

theorem populated (s p v es d rows) (ok : review s p v es d = .ok rows) :
    (∃ x z ds, (x, some (z, ds)) ∈ rows) ∧ ∀ x, (x, none) ∉ rows := by
  obtain ⟨_, _, rs, h, rfl⟩ := (accepted ..).mp ok
  obtain ⟨⟨x, z, ds, mem⟩, all⟩ := Dates.Roles.populated _ _ _ _ _ _ _ _ _ h
  refine ⟨⟨x, z, _, (displayed ..).mpr ⟨ds, mem, rfl⟩⟩, ?_⟩
  intro y hit
  obtain ⟨⟨u, r⟩, m, eq⟩ := List.mem_map.mp hit
  cases r with
  | none => exact all u m
  | some _ => simp at eq

end Dogma.Offset.Register.Audit.Catalog.Maturity
