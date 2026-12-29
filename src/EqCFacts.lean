import EqCRead
set_option autoImplicit false
namespace Compare.C
open Life Life.Model
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
theorem evidence {h : History} {p : Surety.Premises} {s : Surety.Report}
    (ok : Surety.evaluate h p = .ok s) (inactive : p.transfer = .inactive) (full : p.observed = .full)
    {r u : Nat} (remaining : p.remaining = some r) (used : p.used = some u)
    (fixed : visible h = h.events) :
    readFrame h = s.facts ∧ s = Surety.report h p (readFrame h) := by
  obtain ⟨v,val,rfl⟩ := Surety.evaluated ok
  have eq : Surety.scan h.terms [] {} (visible h) = .ok v := by
    cases scan : Surety.scan h.terms [] {} (visible h) with
    | error err =>
      simp only [Surety.validate,scan,inactive,full,remaining,used,bind,Except.bind,pure,Except.pure] at val
      split at val <;> contradiction
    | ok w =>
      simp only [Surety.validate,scan,inactive,full,remaining,used,bind,Except.bind,pure,Except.pure] at val
      repeat' first | contradiction | split at val
      all_goals exact val
  rw [fixed] at eq
  have parsed : readFrame h = v := read_sound eq
  exact ⟨parsed,by rw [parsed]⟩

theorem endEvidence {i : Input} {a : Answer} (ok : evaluate i = .ok a)
    (inactive : change a.transfer = .inactive) :
    readFrame (Timeline.project i.raw) = a.security.facts ∧
    ∀ who, (oldStage i.raw.asOf true i.rules.reading (readFrame (Timeline.project i.raw)) who).map
      (fun x => Obligations.Surety.Route.subsidiary.ready ⟨x,0,false⟩) =
      (Surety.response a.h.asOf (facts a.h a.rules a.book true) a.security.facts who).ground := by
  have d := (graph _ _).mp ok
  have eq := ((Timeline.prepare_iff _ _).mp d.prepared).2.2
  have vis : visible a.h = a.h.events :=
    congrArg History.events ((Timeline.prepare_iff _ _).mp (Timeline.prepared d.prepared).fixed).2.2
  have e := (evidence d.cover inactive rfl rfl rfl vis).1
  rw [eq,e,← d.reading,show i.raw.asOf = a.h.asOf from (congrArg History.asOf eq : (Timeline.project i.raw).asOf = a.h.asOf)]
  exact ⟨rfl,fun who => stage_correct _ (facts a.h a.rules a.book true) rfl _ who⟩
end Compare.C
