import Dogma.OffsetHistoryPrefix

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Dogma.Offset.Register.Audit.Catalog.History



def possible (s : Source) (p : Policy) (v : Veto.Social) (x : Bool × Bool)
    (xs : List Event) (e : Event) (c : Copy) (f : Hearing.File) :=
  live s p v x xs e &&
    !Veto.reject v (Ban.terms (common s.entries s.bar) (caseFile f))
      (statement f f.d.notice.what) x &&
    (Hearing.verdict p.law (LocalKey.coded (toggle (stamped f c e) true)) e.time).allows true

def worlds (s : Source) := Veto.worlds (Ban.common (common s.entries s.bar))

def CanMatter (s : Source) (p : Policy) (v : Veto.Social) (xs : List Event)
    (e : Event) (c : Copy) (f : Hearing.File) :=
  ∃ x : Bool × Bool, s.bar.statute.allows x.1 = true ∧ s.bar.agreement.allows x.2 = true ∧
    ReachedFirst s p v x xs e ∧
    Veto.reject v (Ban.terms (common s.entries s.bar) (caseFile f))
      (statement f f.d.notice.what) x = false ∧
    f.availableRight.allows true = true ∧ LocalKey.Admission p.law (toggle (stamped f c e) true)
      e.time true

theorem worlds_iff (s x) :
    x ∈ worlds s ↔ s.bar.statute.allows x.1 = true ∧ s.bar.agreement.allows x.2 = true :=
  Veto.worlds_iff _ x.1 x.2

theorem possible_iff (s p v xs e c f) :
    (worlds s).any (fun x => possible s p v x xs e c f) = true ↔
      CanMatter s p v xs e c f := by
  simp only [List.any_eq_true, worlds_iff, possible, Bool.and_eq_true, Bool.not_eq_true',
    live_iff, LocalKey.possible, CanMatter, and_assoc]
  rfl



def dispense (s : Source) (p : Policy) (v : Veto.Social) (xs : List Event) (e : Event) :=
  match e.what with
  | .payment _ => false
  | .delivery k _ =>
    (s.copies k).any fun (c : Copy) => (s.acts c.act).any fun (f : Hearing.File) =>
      p.law.view.early == Timing.whenReceived && !f.canPrepay && !f.d.passive.permittedEarly &&
      !(worlds s).any (fun x => possible s p v x xs e c f)

def sufficient (s : Source) (p : Policy) (v : Veto.Social) (xs : List Event) (e : Event) :=
  Maturity.sufficient s p e || dispense s p v xs e

theorem dispense_iff (s p v xs e k who c f) (msg : e.what = .delivery k who)
    (cp : s.copies k = some c) (fd : s.acts c.act = some f) :
    dispense s p v xs e = true ↔
      p.law.view.early = .whenReceived ∧ f.canPrepay = false ∧
      f.d.passive.permittedEarly = false ∧ ¬ CanMatter s p v xs e c f := by
  rw [← possible_iff]
  simp [dispense, msg, cp, fd, Option.any, and_assoc, -List.any_eq_true]

theorem request_iff (s p v xs e k who c f) (msg : e.what = .delivery k who)
    (cp : s.copies k = some c) (fd : s.acts c.act = some f)
    (dest : who = c.text.toParty) (pair : addresses p.law (stamped f c e) = true)
    (gap : (query s.entries (id f.d.passive.b)).bind Entry.setting = none)
    (mode : p.law.view.early = .whenReceived) (unique : clean s.entries = true)
    (sound : Dates.Sound (basis s) (caseFile f)) :
    sufficient s p v xs e = false ↔
      ¬ Mature (Maturity.chosen p.law f e.time) f.d.passive.term ∧
      (Mature (Maturity.chosen p.law f e.time) f.d.active.term ∨
        ∃ q ∈ s.entries, id q.right.b = id f.d.active.b ∧
          q.statute = some (f.d.active.b, f.d.active.term)) ∧
      CanMatter s p v xs e c f := by
  have silent : f.d.passive.permittedEarly = false := by
    rcases sound.2.2 with b | ⟨u,hu,_⟩
    · exact b.2.2
    have no : (basis s).setting (caseFile f).d.passive.b.key = none :=
      congrArg (Option.map setting) gap
    rw [no] at hu
    contradiction
  have quiet : f.canPrepay = false := sound.1.trans silent
  rw [sufficient, Bool.or_eq_false_iff,
    Maturity.request_iff s p e k who c f msg cp fd dest pair gap mode unique sound,
    and_assoc]
  rw [← possible_iff]
  simp [dispense,msg,cp,fd,Option.any,mode,quiet,silent]

theorem repeated (s p v xs e k who c f) (msg : e.what = .delivery k who)
    (cp : s.copies k = some c) (fd : s.acts c.act = some f)
    (mode : p.law.view.early = .whenReceived)
    (quiet : f.canPrepay = false) (silent : f.d.passive.permittedEarly = false)
    (pastUse : ∀ x ∈ worlds s, (past s p v x xs e).failure = none →
        ∃ l ∈ (past s p v x xs e).lines, Marks c.act l) :
    sufficient s p v xs e = true := by
  rw [sufficient,Bool.or_eq_true]
  apply Or.inr
  refine (dispense_iff _ _ _ _ _ _ _ _ _ msg cp fd).mpr ⟨mode,quiet,silent,?_⟩
  rw [← possible_iff, List.any_eq_true]
  rintro ⟨x,mem,h⟩
  have hit := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1
  obtain ⟨done,fresh,_⟩ := (live_delivery _ _ _ _ _ _ _ _ _ _ msg cp fd).mp hit.1
  have used := (used_iff ..).mpr (pastUse x mem done)
  rw [fresh] at used
  contradiction



theorem samePrior (s p v xs ys e) (eq : prior xs e = prior ys e) :
    sufficient s p v xs e = sufficient s p v ys e := by
  simp only [sufficient,dispense,possible,live,past,eq]

theorem atCut (s p v es d e) (t : e.time.through d = true) :
    sufficient s p v (through es d) e = sufficient s p v es e :=
  samePrior _ _ _ _ _ _ (prior_cut es e d t)

def requests (s : Source) (p : Policy) (v : Veto.Social) (es : List Event) (d : Moment) :=
  let xs := through es d
  Maturity.requests (sufficient s p v xs) xs

def review (s : Source) (p : Policy) (v : Veto.Social) (es : List Event) (d : Moment) :
    Except Fault Results :=
  (Maturity.screen s p v es d (sufficient s p v (through es d))).map
    (Maturity.display (Maturity.omitted s p es d))

def balances (s : Source) (p : Policy) (v : Veto.Social) (es : List Event) (d : Moment)
    (ns : List Name) : Except Fault (List Report) :=
  (review s p v es d).map fun rs =>
    rs.map fun r => (r.1, r.2.map fun z => (z.1.failure, ns.map (read s z.1 d)))

theorem accepted (s p v es d rows) :
    review s p v es d = .ok rows ↔
      Maturity.Checked s es d ∧ (through es d).all (sufficient s p v (through es d)) = true ∧
      ∃ rs, hearing s p v es d = .ok rs ∧ rows = Maturity.display (Maturity.omitted s p es d) rs := by
  unfold review Maturity.screen Maturity.Checked
  dsimp only
  split
  · rename_i bad; simp at bad; simp [Except.map,bad]
  split
  · rename_i bad; simp at bad; simp [Except.map,bad]
  split
  · rename_i bad; simp [Except.map,bad]
  split
  · rename_i bad; simp at bad; simp [Except.map,bad]
  rename_i a b c h
  simp [-List.all_eq_true] at a b c h
  cases hearing s p v es d <;> simp [Except.map,a,b,c,h,-List.all_eq_true]
  exact eq_comm

theorem pending (s p v es d ids) (checked : Maturity.Checked s es d) :
    review s p v es d = .error (.earlyData ids) ↔
      (through es d).all (sufficient s p v (through es d)) = false ∧
        ids = requests s p v es d := by
  obtain ⟨a,b,c⟩ := checked
  cases k : (through es d).all (sufficient s p v (through es d)) <;>
    cases h : hearing s p v es d <;>
      simp [review,Maturity.screen,requests,a,b,c,k,h,Except.map,eq_comm]

theorem requested (s p v es d e) (ok : Maturity.Checked s es d)
    (em : e ∈ through es d) :
    (∃ ids, review s p v es d = .error (.earlyData ids) ∧ e.uid ∈ ids) ↔
      sufficient s p v (through es d) e = false := by
  constructor
  · rintro ⟨ids,err,hit⟩
    rw [((pending _ _ _ _ _ _ ok).mp err).2] at hit
    obtain ⟨u,m,bad,eq⟩ := (Maturity.requests_iff ..).mp hit
    rwa [Trace.unique_id ((Trace.ordered_iff ..).mp ok.2.1) m em eq] at bad
  intro bad
  refine ⟨_,(pending _ _ _ _ _ _ ok).mpr ⟨Bool.eq_false_iff.mpr ?_,rfl⟩,
    (Maturity.requests_iff ..).mpr ⟨e,em,bad,rfl⟩⟩
  intro all
  exact Bool.noConfusion (bad.symm.trans (List.all_eq_true.mp all e em))

theorem sameFlags (a b : Event → Bool) (xs : List Event) (eq : ∀ e ∈ xs, a e = b e) :
    xs.all a = xs.all b ∧ Maturity.requests a xs = Maturity.requests b xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons e xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp eq
    obtain ⟨left,right⟩ := ih tail
    unfold Maturity.requests at *
    cases k : b e <;> simp [List.all,List.filter_cons,head,k,left,right]

theorem unchanged (s p v es d)
    (eq : ∀ e ∈ through es d, sufficient s p v (through es d) e = Maturity.sufficient s p e) :
    review s p v es d = Maturity.review s p v es d := by
  obtain ⟨all,ids⟩ := sameFlags _ _ _ eq
  simp only [review,Maturity.review,Maturity.screen,all,ids]

theorem unchecked (s p v es d) (bad : ¬ Maturity.Checked s es d) :
    review s p v es d = Maturity.review s p v es d := by
  by_cases a : clean s.entries = true
  · by_cases b : Trace.ordered (through es d) = true
    · have c : (through es d).filterMap (problems s) ≠ [] := fun h => bad ⟨a,b,h⟩
      simp [review,Maturity.review,Maturity.screen,a,b,c,Except.map]
    simp [review,Maturity.review,Maturity.screen,a,b,Except.map]
  simp [review,Maturity.review,Maturity.screen,a,Except.map]




theorem changed_iff (s p v es d) :
    review s p v es d ≠ Maturity.review s p v es d ↔
      Maturity.Checked s es d ∧ ∃ e ∈ through es d,
        Maturity.sufficient s p e = false ∧ dispense s p v (through es d) e = true := by
  constructor
  · intro diff
    have good : Maturity.Checked s es d := by
      apply Classical.byContradiction
      intro no
      exact diff (unchecked _ _ _ _ _ no)
    refine ⟨good,?_⟩
    apply Classical.byContradiction
    intro no
    apply diff
    apply unchanged
    intro e mem
    cases a : Maturity.sufficient s p e with
    | true => simp [sufficient,a]
    | false =>
      have h : dispense s p v (through es d) e ≠ true := fun t => no ⟨e,mem,a,t⟩
      simp [sufficient,a,h]
  rintro ⟨ok,e,mem,bad,skip⟩ eq
  have old := (Maturity.pending s p v es d _ ok).mpr
    ⟨Bool.eq_false_iff.mpr (fun h => Bool.noConfusion
      (bad.symm.trans (List.all_eq_true.mp h e mem))),rfl⟩
  have req := (requested _ _ _ _ _ _ ok mem).mp
    ⟨_,eq.trans old,(Maturity.requests_iff ..).mpr ⟨e,mem,bad,rfl⟩⟩
  simp [sufficient,skip] at req

theorem preserved (s p v es d)
    (known : ∀ ids, Maturity.review s p v es d ≠ .error (.earlyData ids)) :
    review s p v es d = Maturity.review s p v es d := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨ok,e,mem,bad,_⟩ := (changed_iff ..).mp diff
  exact known _ ((Maturity.pending _ _ _ _ _ _ ok).mpr
    ⟨Bool.eq_false_iff.mpr (fun h => Bool.noConfusion
      (bad.symm.trans (List.all_eq_true.mp h e mem))),rfl⟩)

theorem sameBalances (s p v es d ns)
    (known : ∀ ids, Maturity.review s p v es d ≠ .error (.earlyData ids)) :
    balances s p v es d ns = Maturity.balances s p v es d ns := by
  rw [balances, preserved _ _ _ _ _ known]
  rfl

theorem original (s p v es d)
    (known : ∀ ids, Catalog.review s p v es d ≠ .error (.earlyData ids)) :
    review s p v es d = Catalog.review s p v es d := by
  have old := Maturity.preserved _ _ _ _ _ known
  rw [preserved _ _ _ _ _ (by rw [old]; exact known),old]

theorem postponed (s p v es d) (mode : p.law.view.early = .carryForward) :
    review s p v es d = Catalog.review s p v es d := by
  rw [← Maturity.postponed _ _ _ _ _ mode]
  apply unchanged
  intro e _
  cases msg : e.what with
  | payment => simp [sufficient,dispense,msg]
  | delivery i who =>
    cases a : s.copies i with
    | none => simp [sufficient,dispense,msg,a,Option.any]
    | some c =>
      cases b : s.acts c.act <;> simp [sufficient,dispense,msg,a,b,Option.any,mode]

theorem sameCut (s p v es ys d) (eq : through es d = through ys d) :
    review s p v es d = review s p v ys d := by
  simp only [review,Maturity.screen,Maturity.omitted,hearing,Dates.Roles.review,
    Ban.versions,Detail.audit,explainAll,cut,eq]

theorem future (s p v es ys d) (later : ∀ u ∈ ys, d.earlier u.time = true) :
    review s p v (es ++ ys) d = review s p v es d := by
  have empty : through ys d = [] := by
    apply List.filter_eq_nil.mpr
    intro e em h
    have a := (Moment.before_iff ..).mp (later e em)
    rw [Moment.through_iff] at h
    omega
  apply sameCut
  induction es with
  | nil => exact empty
  | cons e es ih =>
    unfold through at *
    cases h : e.time.through d <;> simp [List.filter_cons,h,ih]




theorem noInterference (s p v xs ys e k who c f) (msg : e.what = .delivery k who)
    (cp : s.copies k = some c) (fd : s.acts c.act = some f)
    (reach : ∀ x ∈ worlds s, (past s p v x xs e).failure = none ↔
      (past s p v x ys e).failure = none)
    (eq : (∃ u ∈ xs, u.time.earlier e.time = true ∧ Delivered s u c.act) ↔
          (∃ u ∈ ys, u.time.earlier e.time = true ∧ Delivered s u c.act)) :
    sufficient s p v xs e = sufficient s p v ys e := by
  have same (x) (mem : x ∈ worlds s) : live s p v x xs e = live s p v x ys e := by
    by_cases done : (past s p v x xs e).failure = none
    · have h := (reach _ mem).mp done
      exact unrelated _ _ _ _ _ _ _ _ _ _ _ msg cp fd done h
        (by rw [receipt_iff _ _ _ _ _ _ _ done, receipt_iff _ _ _ _ _ _ _ h]; exact eq)
    have err : (past s p v x ys e).failure ≠ none := fun h => done ((reach _ mem).mpr h)
    rw [Bool.eq_iff_iff]
    simp only [live,Bool.and_eq_true,Option.isNone_iff_eq_none,done,err,false_and]
  have test : (worlds s).any (fun x => possible s p v x xs e c f) =
      (worlds s).any (fun x => possible s p v x ys e c f) := by
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    apply exists_congr
    intro x
    apply and_congr_right
    intro mem
    simp only [possible,same x mem]
  simp only [sufficient,dispense,msg,cp,fd,Option.any,test]



theorem obstacles_iff (s p v x xs e c f) :
    possible s p v x xs e c f = true ↔
      ReachedFirst s p v x xs e ∧
      x.1 = false ∧
      ¬ (x.2 = true ∧
        (s.bar.byParty = none ∨ s.bar.byParty = some f.d.notice.what.fromParty) ∧
        (s.bar.onClaim = none ∨
          s.bar.onClaim = some (f.d.active.b.deal,f.d.notice.what.active) ∨
          s.bar.onClaim = some (f.d.passive.b.deal,f.d.notice.what.passive)) ∧
        s.bar.above < f.d.notice.what.amount) ∧
      ¬ ((common s.entries s.bar).kind (serial f.d.passive.b) ≠ .other ∨
         v = .either ∧ (common s.entries s.bar).kind (serial f.d.active.b) ≠ .other) ∧
      f.availableRight.allows true = true ∧
      Detail.failed (Detail.checks p.law (LocalKey.coded (toggle (stamped f c e) true))
        e.time) = [] := by
  simp only [possible,Bool.and_eq_true,Bool.not_eq_true',live_iff,Detail.possible,
    Veto.reject,Bool.or_eq_false_iff,Ban.terms,Ban.common,statement]
  simp only [Bool.eq_false_iff, Ne, Bool.and_eq_true, Catalog.scope, Veto.guards_iff, and_assoc]
  rfl

end Dogma.Offset.Register.Audit.Catalog.History
