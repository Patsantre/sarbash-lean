import EqAView

set_option autoImplicit false
namespace Compare.A
open Life Life.Model
open Obligations.DebtAssumption (Decision Problem Finding)
open Obligations.Surety (Moment)

def AInput (i : Input) : Prop :=
  Timeline.Valid i.raw.terms i.raw.events ∧ visible i.raw ≠ [] ∧ observed i = true ∧
    (events i.raw).error? i.raw.terms = none ∧ Represented i.rules (events i.raw)


def OtherChecks (i : Input) : Prop :=
  let h := Timeline.project i.raw
  let p := i.rules
  markFaults h.terms p h.events = none ∧ Ledger.checkSlice h (some h.asOf) = none ∧
    ∃ b v c, Steps h.terms (qualify p) (.initial h.terms) h.events b ∧
      Surety.validate h (facts h p b true) = .ok v ∧
      inspect h p (Surety.report h (facts h p b true) v) = .ok c

theorem debt_project (h : History) (p : Rules) :
    debt (Timeline.project h) p = resultAt h.terms (events h) p h.asOf := by
  unfold debt Transfer.evaluate
  rw [visible_twice]
  rfl

theorem prepared_input {i : Input} (core : AInput i) :
    Timeline.prepare i.raw = .ok (Timeline.project i.raw) :=
  (Timeline.prepare_iff _ _).mpr ⟨core.1,core.2.1,rfl⟩

theorem admit_iff_checks (i : Input) (core : AInput i) :
    Admissible i ↔ OtherChecks i := by
  have fault : transferFault (debt (Timeline.project i.raw) i.rules) = none := by
    rw [debt_project]
    have w := window _ (Timeline.prepared (prepared_input core)) _ (current (Timeline.prepared (prepared_input core)))
    unfold events at w
    rw [visible_twice] at w
    change Window i.raw.terms (events i.raw) _ at w
    unfold transferFault
    rw [phase_eq w core.2.2.2.1]
    cases (events i.raw).pacts.head? with
    | none => rfl
    | some a =>
      simp only
      cases a.route with
      | creditorAndIncoming => cases i.raw.terms.business <;> rfl
      | originalAndIncoming =>
        simp only [Transfer.ordinary]
        cases (events i.raw).consents.isEmpty <;> cases (events i.raw).prior a <;>
          cases (params i.rules i.raw.asOf).contractualConsent <;>
          cases ((events i.raw).sentTo i.raw.terms.creditor).isEmpty <;>
          cases ((events i.raw).delivery a i.raw.terms.creditor).isEmpty <;> rfl
  exact ⟨fun ⟨_,_,_,m,_,l,rest⟩ => ⟨m,l,rest⟩,
    fun ⟨m,l,rest⟩ => ⟨core.1,core.2.1,core.2.2.1,m,fault,l,rest⟩⟩

theorem from_run {i : Input} {a : Answer} (d : Derivation i a) :
    a.h = Timeline.project i.raw ∧ a.transfer = resultAt i.raw.terms (events i.raw) i.rules i.raw.asOf ∧
      (events i.raw).error? i.raw.terms = none := by
  have eq := ((Timeline.prepare_iff _ _).mp d.prepared).2.2.symm
  have atSlice : a.transfer = resultAt i.raw.terms (events i.raw) i.rules i.raw.asOf := by
    rw [Answer.transfer,eq,d.reading,debt_project]
  refine ⟨eq,atSlice,?_⟩
  have checked := d.validB
  rw [atSlice] at checked
  cases e : (events i.raw).error? i.raw.terms with
  | none => rfl
  | some f => simp [transferFault,resultAt,Transfer.Result.phase,e] at checked

theorem role_fields (a : Answer) :
    a.original.person = (zView a.transfer).core.original ∧
    a.original.creditor = (zView a.transfer).core.creditor ∧
    a.original.participates = (zView a.transfer).owesD ∧
    a.incoming.person = (zView a.transfer).core.incoming ∧
    a.incoming.creditor = (zView a.transfer).core.creditor ∧
    a.incoming.participates = (zView a.transfer).core.owesN :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem projected_window (h : History) (va : Timeline.Valid h.terms h.events)
    (seen : visible h ≠ []) : Window h.terms (events h) (close h) := by
  have c := Timeline.prepared ((Timeline.prepare_iff h (Timeline.project h)).mpr ⟨va,seen,rfl⟩)
  have win := window _ c (close h) (fun x m => ((close_mem h x).mp m).2.2)
  unfold events at win
  rw [visible_twice] at win
  exact win


theorem transfer_day (i : Input) (core : AInput i) :
    ∃ d, runOld i.raw (close i.raw) = .ok d ∧
      Compared (oldView (encodeOld i.raw (close i.raw)) (events i.raw) d)
        (zView (debt (Timeline.project i.raw) i.rules))
        (Aligned i.raw.terms i.rules (events i.raw)) := by
  rw [debt_project]
  exact compare_index (projected_window _ core.1 core.2.1) core.2.2.2.1 _ _ core.2.2.2.2



theorem all_runs (i : Input) (core : AInput i) :
    ∃ d, runOld i.raw (close i.raw) = .ok d ∧
      ((∃ err, evaluate i = .error err ∧ ¬ OtherChecks i) ∨
       (∃ a, evaluate i = .ok a ∧ OtherChecks i ∧
         Compared (oldView (encodeOld i.raw (close i.raw)) (events i.raw) d)
           (zView a.transfer) (Aligned i.raw.terms i.rules (events i.raw)))) := by
  obtain ⟨d,old,cmp⟩ := transfer_day i core
  refine ⟨d,old,?_⟩
  have gate := (success_iff i).trans (admit_iff_checks i core)
  cases r : evaluate i with
  | error e =>
    refine Or.inl ⟨e,rfl,fun ok => ?_⟩
    obtain ⟨a,run⟩ := gate.mpr ok
    rw [r] at run
    contradiction
  | ok a =>
    refine Or.inr ⟨a,rfl,gate.mp ⟨a,r⟩,?_⟩
    rw [(from_run ((graph _ _).mp r)).2.1,← debt_project]
    exact cmp


theorem on_answer {i : Input} {a : Answer} (z : Derivation i a)
    (rep : Represented i.rules (events i.raw)) :
    ∃ d, runOld i.raw (close i.raw) = .ok d ∧
      Compared (oldView (encodeOld i.raw (close i.raw)) (events i.raw) d)
        (zView a.transfer) (Aligned i.raw.terms i.rules (events i.raw)) := by
  obtain ⟨va,seen,_⟩ := (Timeline.prepare_iff _ _).mp z.prepared
  obtain ⟨_,eq,well⟩ := from_run z
  rw [eq]
  exact compare_index (projected_window _ va seen) well _ _ rep

theorem answer_eq {i : Input} {a : Answer} (z : Derivation i a)
    (law : Domain i.raw.terms i.rules (events i.raw)) :
    obsOld i.raw (close i.raw) = .ok (zView a.transfer) := by
  obtain ⟨d,left,cmp⟩ := on_answer z law.1
  unfold obsOld
  rw [left,← cmp.2.2.2.mpr law.2]
  rfl


theorem together (i : Input) (core : AInput i)
    (law : Aligned i.raw.terms i.rules (events i.raw)) (other : OtherChecks i) :
    ∃ a, evaluate i = .ok a ∧ obsOld i.raw (close i.raw) = .ok (zView a.transfer) ∧
      obsZ i = .ok (zView a.transfer) := by
  obtain ⟨a,ha⟩ := (success_iff i).mpr ((admit_iff_checks _ core).mpr other)
  exact ⟨a,ha,answer_eq ((graph _ _).mp ha) ⟨core.2.2.2.2,law⟩,by unfold obsZ; rw [ha]; rfl⟩



theorem before_event {h : History} (c : Timeline.Canonical h) (p : Rules)
    {l r : List Event} {e : Event} (row : h.events = l ++ e :: r) (started : e.fact ≠ .opened)
    (clean : (events (prior h e)).error? h.terms = none)
    (rep : Represented p (events (prior h e))) :
    ∃ d, runOld (prior h e) (justBefore e) = .ok d ∧
      Compared (oldView (encodeOld (prior h e) (justBefore e)) (events (prior h e)) d)
        (zView (debt (prior h e) p)) (Aligned h.terms p (events (prior h e))) := by
  obtain ⟨_,can,seen,_⟩ := prefix_cut c row started
  exact compare_index (window _ can _ seen) clean p e.day rep

theorem before_answer {i : Input} {a : Answer} (z : Derivation i a)
    {l r : List Event} {e : Event} (row : a.h.events = l ++ e :: r) (started : e.fact ≠ .opened)
    (clean : (events (prior a.h e)).error? a.h.terms = none)
    (law : Domain a.h.terms a.rules (events (prior a.h e))) :
    obsOld (prior a.h e) (justBefore e) = .ok (zView (debt (prior a.h e) a.rules)) := by
  obtain ⟨_,left,cmp⟩ := before_event (Timeline.prepared z.prepared) a.rules row started clean law.1
  unfold obsOld
  rw [left,← cmp.2.2.2.mpr law.2]
  rfl

theorem at_open {h : History} (c : Timeline.Canonical h)
    {o : Event} {rest : List Event} (first : h.events = o :: rest)
    {q : Moment} (le : q.before (atEvent o) = false) :
    (encodeOld h q).run (atEvent o) = .ok {finding := .notAgreed} := by
  cases a : (events h).pacts.head? with
  | none =>
    rw [show encodeOld h q = empty h.terms q by simp [encodeOld,encode,a]]
    exact none_decision _ c.valid.distinct _ _ le
  | some pact =>
    obtain ⟨_,_,k,d,n,f⟩ := ref_fields h.terms (events h) q
    obtain ⟨_,_,assent,_⟩ := agreement_fields h.terms (events h) q pact a
    have dist := c.valid.distinct
    apply pending _ _ _ _ _ _ _ assent (after_open _ c first pact (hdMem a))
    · rw [d,k]; exact Ne.symm dist.1
    · rw [d,n]; exact dist.2.2.2.1
    · rw [k,n]; exact dist.2.1
    · rw [f]; exact le

theorem file_at_cut {h : History} (c : Timeline.Canonical h)
    {o : Event} {rest : List Event} (first : h.events = o :: rest)
    {q : Moment} (le : q.before (atEvent o) = false) (unitId : Nat)
    (ex : Obligations.ClaimTransfer.ExerciseTerms) {d : Decision}
    (run : runOld h q = .ok d) :
    ((file h.terms (encodeOld h q) (atEvent o) unitId ex).atTime q q).map Prod.snd = .ok d :=
  file_empty _ _ _ _ _ _ _ le (at_open c first le) run

theorem file_with_rows {h : History} (q : Moment) (o : Moment) (unitId : Nat)
    (ex : Obligations.ClaimTransfer.ExerciseTerms) (rows : List Entry) (d : Decision)
    (run : runOld h q = .ok d) :
    let f := file h.terms (encodeOld h q) o unitId ex rows
    ∀ s d', f.atTime q q = .ok (s,d') → d' = d := by
  intro f s d' accepted
  have fromFile := file_decision f q q s d' accepted
  unfold runOld Dossier.run encodeOld at run
  rw [(ref_fields h.terms (events h) q).2.2.2.2.2] at run
  exact Except.ok.inj (fromFile.symm.trans run)



def knownThrough (i : Input) : Moment :=
  if observed i then close i.raw else
  match i.through with
  | none => ⟨0,0⟩
  | some day => close {i.raw with asOf := day}

def guardedOld (i : Input) := (encodeOld i.raw (knownThrough i)).a.decide
  (encodeOld i.raw (knownThrough i)).f (close i.raw) (close i.raw)

local macro "unfoldReview" : tactic => do
  let name := Lean.mkIdent ((Lean.Name.mkNum `_private.Obligations.DebtAssumption 0) ++
    `Obligations.DebtAssumption.Agreement.review)
  `(tactic| simp only [$name:ident])

theorem incomplete (i : Input) (va : Timeline.Valid i.raw.terms i.raw.events)
    (seen : visible i.raw ≠ []) (lack : observed i = false) :
    guardedOld i = .error .incomplete ∧ evaluate i = .error (.incomplete i.through i.raw.asOf) := by
  have before : (knownThrough i).before (close i.raw) = true := by
    unfold knownThrough
    rw [lack]
    cases bound : i.through with
    | none =>
      obtain ⟨x,m⟩ : ∃ x, x ∈ visible i.raw := by
        cases e : visible i.raw with
        | nil => contradiction
        | cons x xs => exact ⟨x,.head ..⟩
      have b := in_slots m
      simp [close,Moment.before,Day]
      <;> omega
    | some d =>
      simp [observed,bound,Option.any] at lack
      simp [close,Moment.before,lack]
  constructor
  · unfold guardedOld Obligations.DebtAssumption.Agreement.decide
    unfoldReview
    simp [before_self,encodeOld,(ref_fields _ _ _).2.2.2.2.2,before,throw,MonadExceptOf.throw]
    rfl
  · have valid := (Timeline.prepare_iff _ (Timeline.project i.raw)).mpr ⟨va,seen,rfl⟩
    simp [evaluate,valid,lack]

theorem guarded_eq (i : Input) (full : observed i = true) :
    guardedOld i = runOld i.raw (close i.raw) := by
  simp only [guardedOld,knownThrough,full,↓reduceIte,runOld,Dossier.run,encodeOld,
    (ref_fields _ _ _).2.2.2.2.2]


theorem no_future (i : Input) (extra : List Event) (late : ∀ e ∈ extra, i.raw.asOf < e.day)
    (va : Timeline.Valid i.raw.terms i.raw.events)
    (va' : Timeline.Valid i.raw.terms (i.raw.events ++ extra)) :
    let j := {i with raw := {i.raw with events := i.raw.events ++ extra}}
    obsOld j.raw (close j.raw) = obsOld i.raw (close i.raw) ∧ evaluate j = evaluate i := by
  intro j
  have pr : Timeline.project j.raw = Timeline.project i.raw :=
    Timeline.project_append _ _ (fun e he => Or.inr (late e he))
  have vis : visible j.raw = visible i.raw := congrArg History.events pr
  constructor
  · simp only [obsOld,runOld,encodeOld,events,close,vis]
  · have eq : Timeline.prepare j.raw = Timeline.prepare i.raw := by
      have pv (h : History) (valid : Timeline.Valid h.terms h.events) :
          Timeline.prepare h = if visible h = [] then .error (.notOpenBy h.terms.debt h.asOf)
            else .ok (Timeline.project h) := by
        unfold Timeline.prepare
        rw [(Timeline.roles_iff _).mpr valid.distinct, if_neg valid.nonempty]
        have scan : Timeline.scan h.terms [] h.events = none := by
          rw [Timeline.scan_iff]
          intro a b rest eq
          exact valid.atRow a b rest eq
        rw [scan]
      rw [pv j.raw va',pv i.raw va,vis,pr]
    unfold evaluate
    rw [eq]
    rfl

end Compare.A
