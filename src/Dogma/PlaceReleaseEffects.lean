import Dogma.PlaceRelease

set_option autoImplicit false

namespace Dogma.Redress.Release.PlaceRelease
open JointAnswer (Terms Pair Settled book fromMoney)

theorem possible (e : Evidence) (h : e ≠ .conflict) : ∃ b, e.allows b = true := by
  cases e <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction


def scenario (v : Accepted.View) (s : Terms) (f : Accepted.File) (r e : Bool) : Pair :=
  ⟨Accepted.consequence v f r, s.rule == Rule.replace && whole .both .distinct (book s f) && e⟩

theorem realizes (v s f t r e) (h : Eligible s f t)
    (hr : f.decision.what.finalReceipt.allows r = true) (he : s.scope.allows e = true) :
    scenario v s f r e ∈ (study v (some s) f t).cases := by
  have a : Accepted.consequence v f r ∈ Accepted.answers v f t := by
    rw [Accepted.answers,if_pos ((Accepted.entered_iff ..).mpr h.1)]
    exact List.mem_map.mpr ⟨r,(Evidence.option_iff ..).mpr hr,rfl⟩
  refine (study_iff ..).mpr ⟨h,(Accepted.answer_iff ..).mp a,e,he,?_⟩
  simp [scenario,JointAnswer.settled_iff,and_assoc]

theorem complete (v s f t) :
    (∃ p, p ∈ (study v (some s) f t).cases) ↔ Eligible s f t := by
  constructor
  · rintro ⟨p,m⟩
    exact ((study_iff ..).mp m).1
  · intro h
    obtain ⟨a,ha⟩ := possible _ h.2.2.2.2.2
    obtain ⟨e,he⟩ := possible _ h.2.2.2.2.1
    exact ⟨_,realizes v s f t a e h ha he⟩

theorem rejected (v i f t) (h : check i f t ≠ .ok) :
    study v i f t = ⟨check i f t,none,none,[]⟩ := by
  cases i <;> simp [study,h]

theorem incompatible (v s f t)
    (h : s.scope = Evidence.conflict ∨ f.decision.what.finalReceipt = Evidence.conflict) :
    (study v (some s) f t).cases = [] ∧ (study v (some s) f t).money = none := by
  have n : check (some s) f t ≠ .ok := by
    rw [Ne,check_iff]
    intro a
    exact h.elim a.2.2.2.2.1 a.2.2.2.2.2
  rw [rejected v _ _ _ n]
  exact ⟨rfl,rfl⟩

theorem ledger (v s f t) (h : Eligible s f t) :
    (study v (some s) f t).figures = some ⟨s.penalty,s.damages,
      Accepted.total (Accepted.parts f f.decision.time .penalty),
      Accepted.total (Accepted.parts f f.decision.time .damages)⟩ ∧
    (study v (some s) f t).money = some (fromMoney s f) := by
  simp [study,(check_iff ..).mpr h,JointAnswer.exactMoney]

theorem money_iff (v s f t b) :
    (∃ p ∈ (study v (some s) f t).cases, p.paymentReleases = b) ↔
    Eligible s f t ∧ ∃ e, s.scope.allows e = true ∧
      (b = true ↔ s.rule = .replace ∧ Settled s f ∧ e = true) := by
  constructor
  · rintro ⟨p,m,rfl⟩
    have a := (study_iff ..).mp m
    exact ⟨a.1,a.2.2⟩
  · rintro ⟨h,w⟩
    obtain ⟨p,m⟩ := (complete v ..).mpr h
    exact ⟨⟨p.act,b⟩,(study_iff ..).mpr ⟨h,((study_iff ..).mp m).2.1,w⟩,rfl⟩

theorem replacement (v s f t) :
    (∃ p ∈ (study v (some s) f t).cases, p.paymentReleases = true) ↔
    Eligible s f t ∧ s.rule = .replace ∧ Settled s f ∧ s.scope.allows true = true := by
  rw [money_iff]
  constructor
  · rintro ⟨h,e,m,c⟩
    obtain ⟨rule,full,rfl⟩ := c.mp rfl
    exact ⟨h,rule,full,m⟩
  · rintro ⟨h,rule,full,m⟩
    exact ⟨h,true,m,by simp [rule,full]⟩

theorem usual_iff (v s f t p) (h : s.rule ≠ Rule.replace) :
    p ∈ (study v (some s) f t).cases ↔ Eligible s f t ∧
      Accepted.Lawful v f t p.act ∧ p.paymentReleases = false := by
  rw [study_iff,Together]
  refine and_congr_right fun a => and_congr_right fun _ => ?_
  obtain ⟨e,m⟩ := possible _ a.2.2.2.2.1
  simp [h,show ∃ e, s.scope.allows e = true from ⟨e,m⟩]

theorem state_iff (v s f t p) (m : p ∈ (study v (some s) f t).cases) :
    (p.obligation = .ended ↔
      Accepted.Ended v f p.act.finalReceipt ∨ p.paymentReleases = true) ∧
    (p.obligation = .remains ↔
      Accepted.Survives v f p.act.finalReceipt ∧ p.paymentReleases = false) := by
  have a := ((study_iff ..).mp m).2.1
  cases eq : p.paymentReleases <;> simp [Pair.obligation,eq,a.2.2.1,a.2.2.2.1]

theorem canEnd (v s f t) :
    (∃ p ∈ (study v (some s) f t).cases, p.obligation = .ended) ↔
    Eligible s f t ∧
    ((f.decision.what.finalReceipt.allows true = true ∧
      (v = .acceptance ∨ v = .qualitySurvives ∧ f.faulty = false)) ∨
     (s.rule = .replace ∧ Settled s f ∧ s.scope.allows true = true)) := by
  constructor
  · rintro ⟨p,m,b⟩
    obtain ⟨h,a,_⟩ := (study_iff ..).mp m
    refine ⟨h,?_⟩
    rcases (state_iff v s f t p m).1.mp b with r | r
    · exact .inl ⟨r.2.1 ▸ a.2.1,r.2.2.resolve_left (improper f t h.1 h.2.2.1)⟩
    · exact .inr ((replacement ..).mp ⟨p,m,r⟩).2
  · rintro ⟨h,⟨hr,hv⟩|cash⟩
    · obtain ⟨e,m⟩ := possible _ h.2.2.2.2.1
      have a := realizes v s f t true e h hr m
      exact ⟨_,a,(state_iff _ _ _ _ _ a).1.mpr (.inl ⟨h.2.1,rfl,.inr hv⟩)⟩
    · obtain ⟨p,m,r⟩ := (replacement v ..).mpr ⟨h,cash⟩
      exact ⟨_,m,(state_iff _ _ _ _ _ m).1.mpr (.inr r)⟩

theorem stillDue (v s f t) (h : Eligible s f t) (u : s.rule ≠ .replace)
    (no : f.decision.what.finalReceipt = .no) (a : v ≠ .quotation) :
    (study v (some s) f t).money = some .no ∧
    (∃ p, p ∈ (study v (some s) f t).cases) ∧
    ∀ p ∈ (study v (some s) f t).cases,
      p.obligation = .remains ∧ p.paymentReleases = false := by
  refine ⟨(ledger v s f t h).2.trans (congrArg some
    (JointAnswer.usual s f t h.1 u h.2.2.2.2.1)),(complete ..).mpr h,?_⟩
  intro p m
  obtain ⟨_,law,neg⟩ := (usual_iff v s f t p u).mp m
  have rec : p.act.finalReceipt = false := by
    simpa [no,Evidence.allows] using law.2.1
  exact ⟨(state_iff _ _ _ _ _ m).2.mpr ⟨⟨h.2.1,.inl ⟨rec,a⟩⟩,neg⟩,neg⟩



theorem line (f : Accepted.File) (k : Accepted.TypeOfSum) (n : Nat)
    (ord : Trace.Admissible f.awards)
    (agree : ∀ e ∈ Accepted.parts f f.decision.time k, e.what.fullAmount = n ∧ 0 < n) :
    Accepted.met f f.decision.time k = true ↔
      0 < n ∧ n ≤ Accepted.total (Accepted.parts f f.decision.time k) := by
  rw [Accepted.met_iff]
  constructor
  · rintro ⟨_,e,m,_,_,le⟩
    exact ⟨(agree e m).2,(agree e m).1 ▸ le⟩
  · rintro ⟨pos,le⟩
    have nonempty : ∃ e, e ∈ Accepted.parts f f.decision.time k := by
      cases h : Accepted.parts f f.decision.time k with
      | nil =>
        rw [h] at le
        exact False.elim (Nat.not_le_of_lt pos le)
      | cons e es => exact ⟨e,List.mem_cons_self ..⟩
    obtain ⟨e,m⟩ := nonempty
    refine ⟨ord,e,m,?_⟩
    rw [(agree e m).1]
    exact ⟨pos,fun w mem => (agree w mem).1,le⟩

theorem both_iff (s f t) (h : Eligible s f t) :
    Accepted.bothBefore f = true ↔ 0 < s.penalty ∧ 0 < s.damages ∧ Settled s f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ord,_⟩ := h.1
  obtain ⟨p,d⟩ := h.2.2.2.1
  rw [Accepted.bothBefore,Bool.and_eq_true,line f _ _ ord p,line f _ _ ord d,Settled]
  omega

theorem sameJournal (v s f t p) (m : p ∈ (study v (some s) f t).cases) :
    (p.act.paidBoth = true ↔ 0 < s.penalty ∧ 0 < s.damages ∧
      whole .both .distinct (book s f) = true) ∧
    (study v (some s) f t).figures = some (book s f) ∧
    Trace.Admissible (intoLedger f) := by
  obtain ⟨h,a,_⟩ := (study_iff ..).mp m
  rw [JointAnswer.settled_iff,← both_iff s f t h,Accepted.both_iff]
  refine ⟨a.2.2.2.2.2.2,?_,JointAnswer.posted f t h.1⟩
  rw [JointAnswer.exactMoney]
  exact (ledger v s f t h).1

theorem replacementWhenBoth (v s f t) (h : Eligible s f t)
    (a : 0 < s.penalty) (b : 0 < s.damages) :
    (∃ p ∈ (study v (some s) f t).cases, p.paymentReleases = true) ↔
    s.rule = .replace ∧ Accepted.bothBefore f = true ∧ s.scope.allows true = true := by
  rw [replacement,both_iff s f t h]
  simp only [h,a,b,true_and]



theorem acceptedSound (v s f t p) (m : p ∈ (study v (some s) f t).cases)
    (u : s.rule ≠ .replace) (clean : f.faulty = false)
    (r : p.act.finalReceipt = true) (a : v ≠ .quotation) :
    (p.act.late = true ∨ WrongPlace f) ∧ p.act.qualityIssue = false ∧
    p.obligation = .ended ∧ p.explained = some .acceptance := by
  obtain ⟨h,law,no⟩ := (usual_iff _ _ _ _ _ u).mp m
  have ended : p.act.original = .ended := law.2.2.1.mpr
    ⟨h.2.1,r,.inr (by cases v <;> simp_all)⟩
  have d : p.act.late = true ∨ WrongPlace f := by
    rw [law.2.2.2.2.1]
    simpa [Deviation,clean] using h.2.2.1
  exact ⟨d,law.2.2.2.2.2.1.trans clean,by simp [Pair.obligation,no,ended],
    by simp [Pair.explained,ended,no,reason]⟩

theorem qualityConflict (s f t) (h : Eligible s f t) (u : s.rule ≠ .replace)
    (bad : f.faulty = true) (full : Accepted.bothBefore f = true)
    (yes : f.decision.what.finalReceipt = .yes) :
    (∃ p ∈ (study .acceptance (some s) f t).cases, p.obligation = .ended) ∧
    (∃ p ∈ (study .qualitySurvives (some s) f t).cases, p.obligation = .remains) ∧
    ¬∃ p ∈ (study .acceptance (some s) f t).cases,
      ∃ q ∈ (study .qualitySurvives (some s) f t).cases, p.obligation = q.obligation := by
  have a (v : Accepted.View) (p : Pair) (m : p ∈ (study v (some s) f t).cases) :
      p.obligation = Accepted.classify v f true := by
    obtain ⟨_,l,no⟩ := (usual_iff _ _ _ _ _ u).mp m
    have mem := (Accepted.answer_iff ..).mpr l
    rw [Accepted.answers,if_pos ((Accepted.entered_iff ..).mpr h.1),yes] at mem
    change p.act ∈ [Accepted.consequence v f true] at mem
    simp at mem
    simp [Pair.obligation,no,mem,Accepted.consequence]
  obtain ⟨x,m⟩ := (complete .acceptance ..).mpr h
  obtain ⟨y,n⟩ := (complete .qualitySurvives ..).mpr h
  obtain ⟨left,right,_⟩ := Accepted.tension f bad full h.2.1
  refine ⟨⟨x,m,(a _ _ m).trans left⟩,⟨y,n,(a _ _ n).trans right⟩,?_⟩
  rintro ⟨p,hp,q,hq,eq⟩
  rw [a _ _ hp,a _ _ hq,left,right] at eq
  contradiction

theorem moneyFormula (s f t) (h : Accepted.Frame f t) :
    fromMoney s f = Evidence.conclude s.scope.options
      (fun e => s.rule == Rule.replace && whole .both .distinct (book s f) && e) := by
  rw [JointAnswer.fromMoney,released,if_pos ((valid_iff ..).mpr (JointAnswer.permitted s f t h))]
  have a : ordinary (JointAnswer.accountFile s f).arrangement (JointAnswer.accountFile s f).incident
      (JointAnswer.accountFile s f).main = (s.rule == Rule.replace) := by
    simp [ordinary,JointAnswer.accountFile,saleWithFault]
  rw [a]
  rfl



theorem instalments (v s f t xs) (h : Eligible s f t)
    (g : Eligible s {f with awards := xs} t)
    (same : ∀ k, Accepted.total (Accepted.parts {f with awards := xs} f.decision.time k) =
      Accepted.total (Accepted.parts f f.decision.time k)) :
    study v (some s) {f with awards := xs} t = study v (some s) f t := by
  let y := {f with awards := xs}
  have b : book s y = book s f := by
    rw [JointAnswer.exactMoney,JointAnswer.exactMoney]
    exact congr (congrArg (Ledger.mk s.penalty s.damages) (same .penalty)) (same .damages)
  have paid : Accepted.bothBefore y = Accepted.bothBefore f := by
    rw [Bool.eq_iff_iff,both_iff s y t g,both_iff s f t h,
      ← JointAnswer.settled_iff,← JointAnswer.settled_iff,b]
  have cash : fromMoney s y = fromMoney s f := by
    rw [moneyFormula s y t g.1,moneyFormula s f t h.1,b]
  have acts : Accepted.answers v y t = Accepted.answers v f t := by
    rw [Accepted.answers,Accepted.answers,if_pos ((Accepted.entered_iff ..).mpr g.1),
      if_pos ((Accepted.entered_iff ..).mpr h.1)]
    have eq : Accepted.consequence v y = Accepted.consequence v f := by
      funext r
      simp only [Accepted.consequence,Accepted.classify,paid]
      rfl
    rw [eq]
  change study v (some s) y t = _
  simp only [study,(check_iff s y t).mpr g,(check_iff s f t).mpr h,if_true,b,cash,acts]

theorem money_unknown_iff (v s f t) :
    (study v (some s) f t).money = some .unknown ↔
    Eligible s f t ∧ s.rule = .replace ∧ Settled s f ∧ s.scope = .unknown := by
  have test (e : Evidence) (a : Bool) :
      Evidence.conclude e.options (fun b => a && b) = .unknown ↔ a = true ∧ e = .unknown := by
    cases e <;> cases a <;> decide
  by_cases h : Eligible s f t
  · rw [(ledger v s f t h).2,Option.some.injEq,moneyFormula s f t h.1,test]
    simp [h,JointAnswer.settled_iff,and_assoc]
  · have n : check (some s) f t ≠ .ok := by rwa [Ne,check_iff]
    simp [rejected v _ _ _ n,h]



theorem contradiction_iff (v s f t) (fr : Accepted.Frame f t) (o : f.otherGround = false)
    (d : Deviation f) (a : JointAnswer.Specified s f) :
    (study v (some s) f t).status = .contradiction ↔
    s.scope = .conflict ∨ f.decision.what.finalReceipt = .conflict := by
  have c := (JointAnswer.compatible_iff ..).mpr a
  have u := (Accepted.entered_iff ..).mpr fr
  obtain ⟨_,_,_,_,_,_,_,_,_,b,_⟩ := fr
  rw [status]
  by_cases known : Accepted.late f = true ∨ f.faulty = true
  · have old : JointAnswer.check (some s) f t ≠ .outside :=
      fun e => ((outside_iff ..).mp e).2.2 known
    simp only [check,old,false_and,if_false]
    rw [← Bool.or_eq_true] at known
    simp [JointAnswer.check,u,b,o,c,known]
    by_cases e : s.scope = .conflict <;> simp [e]
  · have w := (place_no_iff ..).mpr (d.resolve_left known)
    have old := (outside_iff (some s) f t).mpr ⟨(Accepted.entered_iff ..).mp u,o,known⟩
    simp [check,old,w,c]
    by_cases e : s.scope = .conflict <;> simp [e]

end Dogma.Redress.Release.PlaceRelease
