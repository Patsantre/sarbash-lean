import Dogma.OffsetLocalDue




set_option autoImplicit false

namespace Dogma.Offset.Register.Audit.Catalog.Maturity


def chosen (v : Hearing.Policy) (f : Hearing.File) (t : Moment) :=
  if v.checkAt = .sent then f.d.notice.time else t

def unripe (v : Hearing.Policy) (f : Hearing.File) (t : Moment) :=
  v.view.early == .whenReceived && !ready f.d.active (chosen v f t)

theorem unripe_iff (v f t) : unripe v f t = true ↔
    v.view.early = .whenReceived ∧ f.d.active.permittedEarly = false ∧
    ¬ Mature (chosen v f t) f.d.active.term := by
  simp [unripe, ready, ← due_iff]

theorem point (v f t) (h : v.view.early = .whenReceived) :
    Hearing.point v f t = chosen v f t ∧ initial v f t = chosen v f t := by
  simp [Hearing.point, chosen, initial, operative, h]



theorem exception_iff (s f) (unique : clean s.entries = true)
    (sound : Dates.Sound (basis s) (caseFile f)) :
    f.d.active.permittedEarly = true ↔
      ∃ q ∈ s.entries, id q.right.b = id f.d.active.b ∧
        q.statute = some (f.d.active.b, f.d.active.term) := by
  change (caseFile f).d.active.permittedEarly = true ↔ _
  rw [sound.2.1, Dates.Grounds.forRight]
  constructor
  · exact statutory s.entries s.trade f.d.active.b f.d.active.term
  rintro ⟨q, mem, same, law⟩
  have h := (listed s.entries _ q unique).mpr ⟨mem, same⟩
  change ((query s.entries (id f.d.active.b)).bind Entry.statute).map certificate =
    some (bond f.d.active.b, f.d.active.term)
  simp [h, law, certificate]



theorem noAdmission (v f c e) (h : unripe v f e.time = true) (x ok) :
    ¬ LocalKey.Admission v (toggle (stamped f c e) x) e.time ok := by
  obtain ⟨mode, no, late⟩ := (unripe_iff ..).mp h
  rintro ⟨_, _, _, _, _, _, _, r, hr, _, _, _, _, clear⟩
  change some e.time = some r at hr
  cases Option.some.inj hr
  rw [(point _ _ _ mode).1, Dates.adjusted v (toggle (stamped f c e) x) rfl] at clear
  exact clear.1.elim (fun a => Bool.noConfusion (no.symm.trans a)) late


theorem verdict (v f c e) (h : unripe v f e.time = true) :
    Hearing.verdict v (stamped f c e) e.time =
      if f.availableRight = .conflict then .conflict else .no := by
  obtain ⟨mode, no, late⟩ := (unripe_iff ..).mp h
  have fail : Detail.failed (Detail.checks v (stamped f c e) e.time) ≠ [] := by
    intro clean
    obtain ⟨_, _, _, _, _, _, _, r, hr, _, _, _, _, clear⟩ := (Detail.clear ..).mp clean
    change some e.time = some r at hr
    cases Option.some.inj hr
    rw [(point _ _ _ mode).1] at clear
    have a : (Hearing.adjusted v (stamped f c e)).active = f.d.active := by
      unfold Hearing.adjusted
      split <;> rfl
    have must := clear.1
    rw [a] at must
    exact must.elim (fun k => Bool.noConfusion (no.symm.trans k)) late
  rw [Detail.verdict_iff, if_neg fail]
  rfl

theorem firstAction (p y e c who f) (serv : Detail.Received y e c who f)
    (h : unripe p.law f e.time = true) (x) :
    decideAct p y e c who (toggle f x) =
      if f.availableRight = .conflict then none else some (.stop c.act) := by
  have one := (unripe_iff ..).mp h
  rw [Detail.decision p y e c who (toggle f x) serv]
  simp only [Detail.describe, Detail.found, one.1, verdict p.law (toggle f x) c e h]
  by_cases k : f.availableRight = .conflict <;> simp [toggle, k, Detail.outcome]



def bypass (s : Source) (p : Policy) (e : Event) : Bool :=
  match e.what with
  | .payment _ => false
  | .delivery i _ =>
    ((s.copies i).bind fun c => s.acts c.act).any fun f =>
      unripe p.law f e.time && !f.canPrepay && !f.d.passive.permittedEarly

def sufficient (s : Source) (p : Policy) (e : Event) : Bool :=
  bypass s p e || Catalog.sufficient s p e

theorem sufficient_iff (s p e i who c f) (msg : e.what = .delivery i who)
    (cp : s.copies i = some c) (fd : s.acts c.act = some f) :
    sufficient s p e = true ↔
      (unripe p.law f e.time = true ∧ f.canPrepay = false ∧ f.d.passive.permittedEarly = false) ∨
      who ≠ c.text.toParty ∨ addresses p.law (stamped f c e) = false ∨
      (∃ u, (basis s).setting (serial f.d.passive.b) = some u) ∨
      Mature (initial p.law (stamped f c e) e.time) f.d.passive.term := by
  rw [sufficient, Bool.or_eq_true, Catalog.sufficient_iff s p e i who c f msg cp fd]
  simp [bypass, msg, cp, fd, Option.any, and_assoc]

theorem missing_iff (s p e i who c f) (msg : e.what = .delivery i who)
    (cp : s.copies i = some c) (fd : s.acts c.act = some f)
    (dest : who = c.text.toParty) (pair : addresses p.law (stamped f c e) = true)
    (gap : (query s.entries (id f.d.passive.b)).bind Entry.setting = none) :
    sufficient s p e = true ↔
      (unripe p.law f e.time = true ∧ f.canPrepay = false ∧ f.d.passive.permittedEarly = false) ∨
      Mature (initial p.law (stamped f c e) e.time) f.d.passive.term := by
  have noneHere : (basis s).setting (serial f.d.passive.b) = none :=
    congrArg (Option.map setting) gap
  rw [sufficient_iff s p e i who c f msg cp fd]
  simp [dest, pair, noneHere]


theorem mandatory (s p e i who c f) (msg : e.what = .delivery i who)
    (cp : s.copies i = some c) (fd : s.acts c.act = some f)
    (dest : who = c.text.toParty)
    (gap : (query s.entries (id f.d.passive.b)).bind Entry.setting = none)
    (late : ¬ Mature (initial p.law (stamped f c e) e.time) f.d.passive.term)
    (possible : LocalKey.Admission p.law (toggle (stamped f c e) true) e.time true) :
    sufficient s p e = false := by
  have needs : addresses p.law (stamped f c e) = true :=
    required p.law (toggle (stamped f c e) true) _ _ possible
  apply Bool.eq_false_iff.mpr
  intro enough
  rcases (missing_iff s p e i who c f msg cp fd dest needs gap).mp enough with stop | dueNow
  · exact noAdmission _ _ _ _ stop.1 _ _ possible
  exact late dueNow




theorem request_iff (s p e i who c f) (msg : e.what = .delivery i who)
    (cp : s.copies i = some c) (fd : s.acts c.act = some f)
    (dest : who = c.text.toParty) (pair : addresses p.law (stamped f c e) = true)
    (gap : (query s.entries (id f.d.passive.b)).bind Entry.setting = none)
    (mode : p.law.view.early = .whenReceived) (unique : clean s.entries = true)
    (sound : Dates.Sound (basis s) (caseFile f)) :
    sufficient s p e = false ↔
      ¬ Mature (chosen p.law f e.time) f.d.passive.term ∧
      (Mature (chosen p.law f e.time) f.d.active.term ∨
        ∃ q ∈ s.entries, id q.right.b = id f.d.active.b ∧
          q.statute = some (f.d.active.b, f.d.active.term)) := by
  have absent : (basis s).setting (caseFile f).d.passive.b.key = none :=
    congrArg (Option.map setting) gap
  have silent : f.d.passive.permittedEarly = false := by
    rcases sound.2.2 with basic | ⟨u, hu, _⟩
    · exact basic.2.2
    rw [absent] at hu
    contradiction
  have quiet : f.canPrepay = false := sound.1.trans silent
  have day : initial p.law (stamped f c e) e.time = chosen p.law f e.time :=
    (point p.law (stamped f c e) e.time mode).2
  rw [Bool.eq_false_iff, Ne, missing_iff s p e i who c f msg cp fd dest pair gap,
    day, unripe_iff, ← exception_iff s f unique sound]
  cases f.d.active.permittedEarly <;> simp [mode, quiet, silent, ← due_iff, and_comm]

end Dogma.Offset.Register.Audit.Catalog.Maturity
