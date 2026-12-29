import Dogma.MixedBanChoice




set_option autoImplicit false
namespace Dogma.Alternative.MixedBan
open Abstain

variable (h : History) (t : Moment) (r : Parts.Rules) (xs : List Event) (v : Interpretation)

inductive Route where
  | prior
  | gap
  | kept (i : Act)
  deriving Repr, DecidableEq




def route : Route :=
  if enabled h t r xs v then
    match report h t r xs with
    | none => .gap
    | some [i] => .kept i
    | _ => .prior
  else .prior

def Facts (i : Act) : Prop := Scope h t r xs v ∧ Survey h r ∧ Sole h r i

def Fallback : Prop := ¬ Scope h t r xs v ∨ (Survey h r ∧ ¬ ∃ i, Sole h r i)

theorem route_report (i) : route h t r xs v = .kept i ↔
    Scope h t r xs v ∧ report h t r xs = some [i] := by
  rw [← enabled_iff]
  unfold route
  cases enabled h t r xs v with
  | false => simp
  | true =>
    cases report h t r xs with
    | none => simp
    | some ys =>
      cases ys with
      | nil => simp
      | cons j js => cases js <;> simp

theorem route_iff (i) : route h t r xs v = .kept i ↔ Facts h t r xs v i := by
  rw [route_report,sole_iff]
  exact ⟨fun ⟨c,_,_,w,q⟩ => ⟨c,w,q⟩,fun ⟨c,w,q⟩ => ⟨c,c.valid,c.reached,w,q⟩⟩

theorem gap_iff : route h t r xs v = .gap ↔ Scope h t r xs v ∧ ¬ Survey h r := by
  have test : route h t r xs v = .gap ↔
      enabled h t r xs v = true ∧ report h t r xs = none := by
    unfold route
    cases enabled h t r xs v with
    | false => simp
    | true =>
      cases report h t r xs with
      | none => simp
      | some ys =>
        cases ys with
        | nil => simp
        | cons j js => cases js <;> simp
  rw [test,enabled_iff,missing_iff]
  exact and_congr_right fun c => by simp [c.valid,c.reached]

theorem prior_iff : route h t r xs v = .prior ↔ Fallback h t r xs v := by
  have k : route h t r xs v = .prior ↔ route h t r xs v ≠ .gap ∧
      ¬ ∃ i, route h t r xs v = .kept i := by
    cases route h t r xs v <;> simp
  simp only [k,Ne,gap_iff,route_iff,Facts,Fallback]
  by_cases c : Scope h t r xs v
  · by_cases w : Survey h r <;> simp [c,w]
  · simp [c]

def stage : Option Stage :=
  match route h t r xs v with
  | .prior => inspect h t r v.timing xs
  | .gap => none
  | .kept i => some (.fixed (.silent h.stop i))

def outcome : Option (Pick × Status) :=
  match stage h t r xs v with
  | some (.fixed p) => some (p,status h t r xs p)
  | _ => none




def decision : Option Clock.Decision :=
  match route h t r xs v with
  | .prior => Abstain.decideAt r t xs (some (h,v.timing))
  | .gap => none
  | .kept i =>
    let p := Pick.silent h.stop i
    (response r.a p (status h t r xs p)).map Clock.Decision.decided

theorem preserve (k : Fallback h t r xs v) :
    stage h t r xs v = inspect h t r v.timing xs ∧
    outcome h t r xs v = Abstain.result h t r v.timing xs ∧
    decision h t r xs v = Abstain.decideAt r t xs (some (h,v.timing)) := by
  simp only [stage,outcome,Abstain.result,decision,(prior_iff ..).mpr k]
  exact ⟨trivial,rfl,trivial⟩

theorem strict (g) :
    stage h t r xs (.strict g) = inspect h t r g xs ∧
    outcome h t r xs (.strict g) = Abstain.result h t r g xs ∧
    decision h t r xs (.strict g) = Abstain.decideAt r t xs (some (h,g)) :=
  preserve h t r xs (.strict g) (.inl fun c => by cases c.rule)

theorem stage_iff (s) : stage h t r xs v = some s ↔
    (Fallback h t r xs v ∧ Determines h t r v.timing xs s) ∨
    ∃ i, Facts h t r xs v i ∧ Stage.fixed (.silent h.stop i) = s := by
  simp only [stage,← prior_iff,← route_iff,← Abstain.inspect_iff]
  cases route h t r xs v <;> simp

theorem outcome_iff (p z) : outcome h t r xs v = some (p,z) ↔
    stage h t r xs v = some (.fixed p) ∧ StatusOf h t r xs p z := by
  rw [← status_iff]
  unfold outcome
  cases stage h t r xs v with
  | none => simp
  | some s =>
    cases s with
    | fixed q => simp; intro e; rw [e]
    | _ => simp

theorem completed {i} (f : Facts h t r xs v i) :
    Kept r.a h t i ∧ status h t r xs (.silent h.stop i) = .restraint .completed := by
  obtain ⟨c,w,m,a,n,_⟩ := f
  have k : Kept r.a h t i := ⟨c.reached,w i m a,n⟩
  have ord : h.start.through h.stop = true := by simp [Moment.through,c.valid.2.2.1]
  exact ⟨k,congrArg Status.restraint ((kept_iff _ _ _ _ ord).mpr k)⟩

theorem decision_iff (q) : decision h t r xs v = some (.decided q) ↔
    (Fallback h t r xs v ∧ ask h t r v.timing xs = some q) ∨
    ((∃ i, Facts h t r xs v i) ∧ q = .discharged) := by
  simp only [decision,← prior_iff,← route_iff]
  cases e : route h t r xs v with
  | prior => simp [Abstain.decided_iff]
  | gap => simp
  | kept i =>
    have done := (completed _ _ _ _ _ ((route_iff ..).mp e)).2
    simp [done,response,eq_comm]



theorem fixed_iff (pos : Positive r) (u i) :
    stage h t r xs v = some (.fixed (.silent u i)) ↔
    u = h.stop ∧ Facts h t r xs v i := by
  rw [stage_iff]
  constructor
  · rintro (⟨_,_,_,c,_⟩ | ⟨j,f,e⟩)
    · exact (notBans r pos c.1).elim
    · cases e; exact ⟨rfl,f⟩
  · rintro ⟨rfl,f⟩; exact .inr ⟨_,f,rfl⟩



theorem ban_iff (pos : Positive r) (miss : Missed t r xs)
    (perf : r.view.after = .performance) (p : Pick) :
    (stage h t r xs v = some (.fixed p) ∧ p.act.mode = .abstain) ↔
    ∃ i, p = .silent h.stop i ∧ Facts h t r xs v i := by
  constructor
  · rintro ⟨eq,n⟩
    rcases (stage_iff ..).mp eq with ⟨_,d⟩|⟨i,f,e⟩
    · exact (strictExcludes h t r xs pos miss perf v.timing p n
        ((Abstain.inspect_iff ..).mpr d)).elim
    · exact ⟨i,(Stage.fixed.inj e).symm,f⟩
  · rintro ⟨i,rfl,f⟩
    exact ⟨(fixed_iff _ _ _ _ _ pos _ _).mpr ⟨rfl,f⟩,f.2.2.2.1⟩


theorem restraint_iff (pos : Positive r) (u i z) :
    outcome h t r xs v = some (.silent u i,z) ↔
    u = h.stop ∧ Facts h t r xs v i ∧ z = .restraint .completed := by
  rw [outcome_iff,fixed_iff _ _ _ _ _ pos,← status_iff]
  constructor
  · rintro ⟨⟨rfl,f⟩,rfl⟩
    exact ⟨rfl,f,(completed _ _ _ _ _ f).2⟩
  · rintro ⟨rfl,f,rfl⟩
    exact ⟨⟨rfl,f⟩,(completed _ _ _ _ _ f).2⟩

theorem byReport (c : Scope h t r xs v) (i) :
    outcome h t r xs v = some (.silent h.stop i,.restraint .completed) ↔
    report h t r xs = some [i] := by
  rw [restraint_iff _ _ _ _ _ c.kinds.1,← route_iff,route_report]
  simp [c]



theorem byAuthority (m : Mixed r) (perf : r.view.after = .performance)
    (away : holder r.view.reading r.a ≠ r.a.d)
    (start : r.a.deadline.earlier h.start = true) (n : Clear h.stop r xs) (i) :
    stage h t r xs (.commonEnd h.stop) = some (.fixed (.silent h.stop i)) ↔
    may h h.stop r .completion xs r.a.d i = true ∧ report h t r xs = some [i] := by
  rw [fixed_iff _ _ _ _ _ m.1,sole_iff]
  constructor
  · rintro ⟨_,c,w,q⟩
    exact ⟨(originalMay _ _ _ _ _ c _ c.atStop (Moment.trans start c.valid.2.2.1)
      (by simp [Moment.through]) i).mpr q.1,c.valid,c.reached,w,q⟩
  · rintro ⟨p,b,e,w,q⟩
    have free := (beq_iff_eq _ _).mp ((Bool.and_eq_true _ _).mp p).1
    have k := (originalPower h h.stop r xs m.1 (Moment.trans start b.2.2.1)
      away perf n .completion).mp free
    exact ⟨rfl,⟨rfl,m,perf,start,e,b,k.1,k.2,n⟩,w,q⟩



theorem paid_iff (pos : Positive r) (miss : Missed t r xs)
    (perf : r.view.after = .performance) (no : Clear t r xs) :
    decision h t r xs v = some (.decided .discharged) ↔ ∃ i, Facts h t r xs v i := by
  have old : ask h t r v.timing xs ≠ some .discharged := by
    unfold ask
    cases eq : inspect h t r v.timing xs with
    | none => simp
    | some s =>
      cases s with
      | power _ | tie => simp
      | fixed p =>
        have c := ((exercised ..).mp eq).2.2.1
        cases p with
        | regular x => exact (noRegular _ _ _ miss perf no x c.1 c.2).elim
        | silent u i => exact (notBans r pos c.1).elim
  rw [decision_iff]
  simp [old]

theorem paidAtEnd (m : Mixed r) (miss : Missed h.stop r xs)
    (perf : r.view.after = .performance) (no : Clear h.stop r xs)
    (start : r.a.deadline.earlier h.start = true) :
    decision h h.stop r xs (.commonEnd h.stop) = some (.decided .discharged) ↔
    ∃ i, report h h.stop r xs = some [i] := by
  rw [paid_iff _ _ _ _ _ m.1 miss perf no]
  constructor
  · rintro ⟨i,c,w,s⟩
    exact ⟨i,(sole_iff ..).mpr ⟨c.valid,c.reached,w,s⟩⟩
  · rintro ⟨i,k⟩
    obtain ⟨b,e,w,s⟩ := (sole_iff ..).mp k
    exact ⟨i,⟨rfl,m,perf,start,e,b,b,miss,no⟩,w,s⟩



theorem gap (c : Scope h t r xs v) (w : ¬ Survey h r) :
    stage h t r xs v = none ∧ outcome h t r xs v = none ∧ decision h t r xs v = none := by
  simp [outcome,stage,decision,(gap_iff ..).mpr ⟨c,w⟩]

theorem earlier (before : t.earlier h.stop = true) :
    stage h t r xs v = inspect h t r v.timing xs ∧
    outcome h t r xs v = Abstain.result h t r v.timing xs ∧
    decision h t r xs v = Abstain.decideAt r t xs (some (h,v.timing)) := by
  apply preserve
  left
  intro c
  have f := (complement ..).mpr c.reached
  rw [f] at before
  contradiction

theorem oneSubject (p) (fixed : stage h t r xs v = some (.fixed p)) :
    required r.a [p.act] = true ∧
    ∀ q, stage h t r xs v = some (.fixed q) → q = p := by
  refine ⟨?_,fun q b => Stage.fixed.inj (Option.some.inj (b.symm.trans fixed))⟩
  apply (one ..).mpr
  rcases (stage_iff ..).mp fixed with ⟨_,b,_,c,_⟩|⟨i,⟨s,_,a⟩,e⟩
  · exact ⟨b.1.2.2.1,(atStake _ _ _ _ _ _ c).1⟩
  · cases e; exact ⟨s.valid.1.2.2.1,a.1⟩

def demands (ds : List Demand) :=
  route h t r xs v == .prior && demand h t r v.timing xs ds

theorem demands_iff (ds) : demands h t r xs v ds = true ↔
    ∃ b, decision h t r xs v = some (.decided (.claim b)) ∧ ds = [b.answer] := by
  simp only [demands,Bool.and_eq_true,beq_iff_eq,prior_iff,Abstain.demand_iff,decision_iff]
  constructor
  · rintro ⟨f,b,a,e⟩; exact ⟨b,.inl ⟨f,a⟩,e⟩
  · rintro ⟨b,(⟨f,a⟩|⟨_,g⟩),e⟩
    · exact ⟨f,b,a,e⟩
    · cases g

theorem noCumulative (d e ds) : demands h t r xs v (d::e::ds) = false := by
  simp [demands,neverTogether]



theorem persists (p u) (was : stage h t r xs v = some (.fixed p))
    (le : t.through u = true) (later : Base h u r xs) :
    stage h u r xs v = some (.fixed p) := by
  rw [stage_iff] at was ⊢
  rcases was with ⟨f,b⟩|⟨i,⟨s,w,q⟩,e⟩
  · have old := (Abstain.inspect_iff ..).mpr b
    refine .inl ⟨?_,(Abstain.inspect_iff ..).mp (Abstain.persists _ _ _ _ _ _ _ old le later)⟩
    by_cases c : Scope h u r xs v
    · by_cases reached : h.stop.through t = true
      · have earlierScope : Scope h t r xs v := {c with valid := b.1, reached := reached}
        exact Or.inr (f.resolve_left (fun no => no earlierScope))
      · have within : t.through h.stop = true := by
          simp only [Moment.through_iff] at reached ⊢
          omega
        have late := Moment.trans c.start c.valid.2.2.1
        have free := (originalPower h h.stop r xs c.kinds.1 late c.miss.1 c.perf c.no
          v.timing).mpr ⟨c.atStop,c.miss⟩
        have stop := Abstain.persists _ _ _ _ _ _ _ old within c.atStop
        rw [free] at stop
        cases stop
    · exact Or.inl c
  · exact .inr ⟨i,⟨{s with valid := later,reached := Moment.inclusive s.reached le},w,q⟩,e⟩




theorem noSecond (pos : Positive r) (i u)
    (win : stage h t r xs v = some (.fixed (.silent h.stop i)))
    (le : t.through u = true) (later : Base h u r xs) :
    outcome h u r xs v = some (.silent h.stop i,.restraint .completed) ∧
    (∀ p z, outcome h u r xs v = some (p,z) → p = .silent h.stop i ∧ z = .restraint .completed) ∧
    decision h u r xs v = some (.decided .discharged) ∧
    ∀ ds, demands h u r xs v ds = false := by
  have now := persists h t r xs v _ _ win le later
  have facts := ((fixed_iff h u r xs v pos _ _).mp now).2
  have paid := (restraint_iff _ _ _ _ _ pos _ _ _).mpr ⟨rfl,facts,rfl⟩
  refine ⟨paid,?_,(decision_iff ..).mpr (.inr ⟨⟨i,facts⟩,rfl⟩),?_⟩
  · intro p z eq
    exact Prod.mk.inj (Option.some.inj (eq.symm.trans paid))
  · intro ds
    simp [demands,(route_iff ..).mpr facts]



theorem priorWins (pos : Positive r) (x)
    (old : inspect h t r v.timing xs = some (.fixed (.regular x)))
    (le : x.time.through h.stop = true) :
    stage h t r xs v = some (.fixed (.regular x)) ∧
    decision h t r xs v = Abstain.decideAt r t xs (some (h,v.timing)) := by
  have no : ¬ Scope h t r xs v := by
    intro c
    obtain ⟨_,m,k,_⟩ := (mixed _ _ _ _ _ pos x).mp old
    have y := (prefix_iff h h.stop r v.timing xs t (.regular x) c.atStop.1
      c.reached c.valid.1).mpr ⟨⟨m,k⟩,le⟩
    exact noRegular _ _ _ c.miss c.perf c.no x y.1 y.2
  have e := preserve _ _ _ _ _ (Or.inl no)
  exact ⟨e.1.trans old,e.2.2⟩

end Dogma.Alternative.MixedBan
