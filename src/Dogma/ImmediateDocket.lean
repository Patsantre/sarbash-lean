import Dogma.ImmediateReview
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated

inductive Fault where
  | history (e : Integrated.Error)
  | noBasis (e : Reason)
  | notCurrent
  | papers
  | partialRecord
  | several
  | noRepeat (e : Problem)
  | clash

def openAt (i : Integrated.Request) (d : Duty) (s : Packet) :=
  (atEvent d.paid).through s.asOf && decide (s.asOf.day≤i.input.story.raw.asOf) &&
    i.input.story.raw.events.all (fun x => (atEvent x).through s.asOf)

def docket (i : Integrated.Request) (n : EventId) (s : Packet) : Except Fault Answer :=
  match Integrated.evaluate i strict with
  | .error e => .error (.history e)
  | .ok z =>
    match duty z n with
    | none => .error (.noBasis (reason z n))
    | some d =>
      if acceptable i n d s then .ok (answer d s)
      else if openAt i d s then .error .papers else .error .notCurrent

theorem records (i n s x) : docket i n s=.ok x ↔ inspect i n s=some x := by
  unfold docket inspect
  cases Integrated.evaluate i strict with
  | error => simp [Except.toOption,bind,Option.bind]
  | ok z =>
    cases u : duty z n with
    | none => simp [Except.toOption,bind,Option.bind,u]
    | some d => cases v : acceptable i n d s <;> cases k : openAt i d s <;>
      simp [Except.toOption,bind,Option.bind,u,v,k]

theorem attaches (i n s x) (h : docket i n s=.ok x) :
    ∃ r, Public.obligation i strict n=.ok (some x.duty,some x.duty,.live r) ∧ 0<r ∧
    Relevant i n x.duty s ∧ x.sent=s.outcome .dispatch ∧ x.received=s.outcome .delivery := by
  obtain ⟨z,d,a,b,c,valid,rfl⟩ := (checked ..).mp ((records ..).mp h)
  obtain ⟨_,n',live⟩ := (reason_iff ..).mp ((duty_iff ..).mpr c)
  refine ⟨n',(Public.obligation_iff ..).mpr ⟨z,a,b,c.1,c.2,live⟩,?_,valid,rfl,rfl⟩
  rw [reason,(discharge_iff ..).mpr c.1] at live
  obtain ⟨_,_,_,_,pos⟩ := (positive ..).mp live
  exact pos

theorem due (i n s x) (ok : docket i n s=.ok x) (v) :
    (match v with | Trigger.dispatch => x.sent | .delivery => x.received)=.missed ↔
    (s.scope v).expired=.yes ∧ (s.scope v).exhaustive=.yes ∧
    ∀ m ∈ s.mail, recorded s.asOf m=true → timely s.asOf m v=.no := by
  obtain ⟨_,_,_,_,a,b⟩ := attaches _ _ _ _ ok
  rw [←failure]
  cases v <;> simp [a,b]

theorem proved (i n s x) (ok : docket i n s=.ok x) (v) :
    (match v with | Trigger.dispatch => x.sent | .delivery => x.received)=.performed ↔
    ∃ m ∈ s.mail, recorded s.asOf m=true ∧ Related x.duty s.asOf m ∧
       ∃ a, act s.asOf m v=some a ∧ a.prompt=.yes := by
  obtain ⟨_,_,_,valid,a,b⟩ := attaches _ _ _ _ ok
  have fact := valid.2.2.2.2.2
  have eq : (match v with | Trigger.dispatch => x.sent | .delivery => x.received)=s.outcome v := by
    cases v <;> simp [a,b]
  rw [eq,fulfilled]
  constructor
  · rintro ⟨m,h,k,t⟩;exact ⟨m,h,k,(fact _ h k).2,t⟩
  rintro ⟨m,h,k,_,t⟩;exact ⟨m,h,k,t⟩

end Dogma.Repeat.Immediate
