import FixFilingLimits




set_option autoImplicit false
namespace Revision.FilingReview
open Life Life.Ledger Mixed

variable {i u : Input} {z y : Answer} {a b : Audit} {fs gs : List Filing}
  {r : Row} {f : Filing} {es xs : List Event}

def replace (i : Input) (es : List Event) :=
  {i with story := {i.story with raw := {i.story.raw with events := es}}}

def Admissible (i : Input) : Prop :=
  validate i = none ∧
  Timeline.Valid i.story.raw.terms (principalInput i.story).raw.events

theorem admissible (ok : evaluate i = .ok z) : Admissible i := by
  refine ⟨?_,(Timeline.prepare_iff ..).mp ((Model.graph ..).mp (accepted ok).1).prepared |>.1⟩
  unfold evaluate at ok
  cases v : validate i <;> simp [v] at ok ⊢

theorem project_core (story : Model.Input) :
    visible (principalInput story).raw =
      (visible story.raw).filter (fun e => !separate story.rules e) := by
  have commute (p q : Event → Bool) (xs : List Event) :
      (xs.filter p).filter q = (xs.filter q).filter p := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      cases hp : p e <;> cases hq : q e <;> simp [List.filter_cons,hp,hq,ih]
  exact commute ..

private theorem notices (i : Input) (es : List Event)
    (same : visible (principalInput (replace i es).story).raw =
      visible (principalInput i.story).raw) :
    Notice.check (principalInput (replace i es).story) i.offsets =
      Notice.check (principalInput i.story) i.offsets := by
  have each (past xs : List Event) :
      Notice.scan (principalInput (replace i es).story) i.offsets past xs =
      Notice.scan (principalInput i.story) i.offsets past xs := by
    induction xs generalizing past with
    | nil => rfl
    | cons e xs ih =>
      have row : Notice.row (principalInput (replace i es).story) i.offsets past e =
          Notice.row (principalInput i.story) i.offsets past e := by
        unfold Notice.row
        cases e.fact <;> rfl
      rw [Notice.scan,Notice.scan,row,ih]
  unfold Notice.check
  rw [same,each]



theorem same_evening (ok : evaluate i = .ok z)
    (same : visible (replace i es).story.raw = visible i.story.raw) :
    evaluate (replace i es) = .ok z ↔ Admissible (replace i es) := by
  refine ⟨admissible,?_⟩
  rintro ⟨valid,chrono⟩
  have seen : visible (principalInput (replace i es).story).raw =
      visible (principalInput i.story).raw := by rw [project_core,project_core,same]; rfl
  have project : Timeline.project (principalInput (replace i es).story).raw =
      Timeline.project (principalInput i.story).raw := by unfold Timeline.project; rw [seen]; rfl
  have prep := ((Model.graph ..).mp (accepted ok).1).prepared
  have after := Timeline.same_result (g := (principalInput (replace i es).story).raw) prep chrono project
  have core : Model.evaluate (principalInput (replace i es).story) =
      Model.evaluate (principalInput i.story) := by
    unfold Model.evaluate
    rw [prep,after]
    rfl
  have back : returns (replace i es) = returns i := by unfold returns; rw [same]; rfl
  have doc := notices i es seen
  have init := (admissible ok).1
  refine Eq.trans ?_ ok
  unfold evaluate
  simp only [init,valid,core,same,back,doc,show (replace i es).offsets = i.offsets from rfl]
  rfl

theorem same_visible (ok : run i fs = .ok a)
    (same : visible (replace i es).story.raw = visible i.story.raw)
    (docs : visibleFilings i.story.raw.asOf gs = visibleFilings i.story.raw.asOf fs) :
    run (replace i es) gs = .ok a ↔ Admissible (replace i es) := by
  obtain ⟨ev,eq⟩ := run_iff.mp ok
  rw [run_iff,same_evening ev same]
  have money : payments (replace i es) = payments i := by
    unfold payments returns
    rw [same]; rfl
  have day : (replace i es).story.raw.asOf = i.story.raw.asOf := rfl
  simp only [audit,money,day,docs] at eq ⊢
  exact ⟨And.left, fun legal => ⟨legal,eq⟩⟩

theorem future (ok : run i fs = .ok a)
    (later : ∀ e ∈ es, i.story.raw.asOf < e.day)
    (unseen : ∀ f ∈ gs, i.story.raw.asOf < f.day) :
    run (replace i (i.story.raw.events ++ es)) (fs ++ gs) = .ok a ↔
      Admissible (replace i (i.story.raw.events ++ es)) := by
  apply same_visible ok
  · exact congrArg History.events (Timeline.project_append i.story.raw es
      (fun e h => .inr (later e h)))
  · have empty : visibleFilings i.story.raw.asOf gs = [] :=
      List.filter_eq_nil.mpr (fun f mem day =>
        Nat.not_le.mpr (unseen _ mem) (of_decide_eq_true day))
    unfold visibleFilings at *
    rw [filter_join,empty,List.append_nil]


theorem hidden_documents (i : Input) (fs gs : List Filing)
    (same : visibleFilings i.story.raw.asOf fs = visibleFilings i.story.raw.asOf gs) :
    run i fs = run i gs := by
  simp only [run,audit,same]

end Revision.FilingReview
