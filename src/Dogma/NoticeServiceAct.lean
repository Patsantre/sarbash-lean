import Dogma.NoticeThingMail
import Dogma.LateAfter




set_option autoImplicit false
namespace Dogma.Repeat.NoticeService
open NoticeThing (Transfer)
open Accepted (State View)
open Accepted.Completion (Scope)

def service : Object → Bool
  | .service _ => true
  | _ => false

theorem service_iff (o) : service o = true ↔ ∃ j, o = .service j := by
  cases o <;> simp [service]



def recorded (x : Transfer) (t : Moment) :=
  (Transfer.supported x.file.debt || service x.file.debt.object) &&
  x.cause == .paid && x.record.order.claim == x.file.debt &&
  Personal.Promise.Natural.proper x.file x.time [x.act] &&
  x.act.what.units == x.file.debt.units && x.record.goods.received && !x.record.faulty &&
  Standard.response .alternative x.record.order.atPlace x.record.goods.place == .yes &&
  x.time.through t

structure Facts (x : Transfer) (t : Moment) : Prop where
  subject : Transfer.Subject x.file.debt ∨ ∃ j, x.file.debt.object = .service j
  own : x.cause = .paid
  same : x.record.order.claim = x.file.debt
  history : Personal.Promise.Natural.History x.file x.time [x.act]
  volume : x.act.what.units = x.file.debt.units
  received : x.record.goods.received = true
  quality : x.record.faulty = false
  place : Standard.Allowed .alternative x.record.order.atPlace x.record.goods.place
  seen : x.time.through t = true

theorem recorded_iff (x t) : recorded x t = true ↔ Facts x t := by
  simp only [recorded,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',
    Transfer.subject_iff,service_iff,Personal.Promise.Natural.history_iff,Standard.correct_iff,and_assoc]
  constructor
  · rintro ⟨s,o,b,h,v,r,q,p,a⟩
    exact ⟨s,o,b,h,v,r,q,p,a⟩
  intro h
  exact ⟨h.subject,h.own,h.same,h.history,h.volume,h.received,h.quality,h.place,h.seen⟩

variable {x : Transfer} {t : Moment}

theorem Facts.identity (h : Facts x t) : Qualifies x.file.debt x.act :=
  (h.history.2.2.2.2.2 x.act (by simp)).1



theorem Facts.account (h : Facts x t) (a : Personal.Promise.Natural.Terms)
    (k : Key) (loss : Option Nat) :
    ∃ z, Personal.Promise.Natural.read x.cover x.file x.time [x.act] a k loss = some z ∧
      z.special = none ∧ z.account.openAmount = 0 ∧ z.account.extra = 0 := by
  have p : Received x.file.debt x.time [x.act] x.file.debt.units := by
    apply (received_iff ..).mp
    simp [Dogma.volume,(direct_iff ..).mpr h.identity,h.volume,
      show x.act.time.through x.time = true by simp [Transfer.time,Moment.through]]
  have r : ∃ z, Personal.Promise.Natural.read x.cover x.file x.time [x.act] a k loss = some z := by
    simp [Personal.Promise.Natural.read,(Personal.Promise.Natural.history_iff ..).mpr h.history]
  obtain ⟨z,e⟩ := r
  exact ⟨z,e,by simpa using Personal.Promise.Natural.accepted _ _ _ _ _ _ _ _ _ e p (Nat.le_refl _)⟩

theorem Facts.proper (h : Facts x t) : Accepted.Proper x.record ↔
    x.time.through x.record.order.due = true := by
  have a := h.identity
  have b := h.volume
  rw [← h.same] at a b
  simp only [Accepted.Proper,Quality.Exact,← Moment.through_iff,Transfer.time,Transfer.act,
    h.received,h.quality,h.place,show Qualifies x.record.order.claim x.record.goods.act from a,
    show x.record.goods.act.what.units = x.record.order.claim.units from b,true_and,and_true]

def point (v : Scope) (x : Transfer) : Moment :=
  match v with
  | .delivery => x.time
  | .decision _ => x.record.decision.time

structure Stage where
  act : Item Delivery
  late : Bool
  choice : Option Bool
  acceptedAt : Option Moment
  state : State
  endedAt : Option Moment
  deriving Repr, DecidableEq

def stage (v : Scope) (x : Transfer) (k : Option Bool) (s : State) : Stage :=
  ⟨x.act,Accepted.late x.record,k,if k = some true then some (point v x) else none,
   s,if s = .ended then some (point v x) else none⟩



def stages (v : Scope) (x : Transfer) (t : Moment) : List Stage :=
  if recorded x t then
    match v with
    | .delivery => (Accepted.Completion.read v x.record t).map (stage v x (some true))
    | .decision r =>
      if x.record.decision.time.through t then
        (Accepted.answers r x.record t).map fun z => stage v x (some z.finalReceipt) z.original
      else [stage v x none .noConclusion]
  else []

def Origin (v : Scope) (x : Transfer) (t : Moment) (k : Option Bool) (s : State) : Prop :=
  match v with
  | .delivery =>
    k = some true ∧ s = (if x.record.otherGround = false ∧
      x.time.through x.record.order.due = true then .ended else .noConclusion)
  | .decision r =>
    (x.record.decision.time.through t = false ∧ k = none ∧ s = .noConclusion) ∨
    ∃ z, Accepted.Lawful r x.record t z ∧ k = some z.finalReceipt ∧ s = z.original

def Describes (v : Scope) (x : Transfer) (t : Moment) (e : Stage) :=
  Facts x t ∧ ∃ k s, Origin v x t k s ∧ e = stage v x k s

theorem directTitle (h : Facts x t) :
    Accepted.Completion.read .delivery x.record t =
    [if x.record.otherGround = false ∧ x.time.through x.record.order.due = true
      then .ended else .noConclusion] := by
  have here : x.record.goods.act.time.through t = true := h.seen
  have ok := h.proper
  simp only [Accepted.Proper,h.received,h.quality,eq_self_iff_true,and_true] at ok
  simp only [Accepted.Completion.read,Accepted.Completion.title,Bool.and_eq_true,
    Bool.not_eq_true',here,h.quality,Quality.complete_iff,h.received,eq_self_iff_true,and_true,
    ok]

theorem stages_iff (v x t e) : e ∈ stages v x t ↔ Describes v x t e := by
  unfold stages Describes
  split
  · next ok =>
    have h := (recorded_iff ..).mp ok
    rw [and_iff_right h]
    cases v with
    | delivery => simp [directTitle h,Origin,and_assoc]
    | decision r =>
      have seen (z) (a : Accepted.Lawful r x.record t z) :
          x.record.decision.time.through t = true := a.1.2.2.2.2.2.2.2.2.2.1
      simp only [Origin]
      split
      · next b =>
        simp only [List.mem_map,Accepted.answer_iff,b,Bool.true_eq_false,false_and,false_or]
        constructor
        · rintro ⟨z,u,rfl⟩
          exact ⟨_,_,⟨z,u,rfl,rfl⟩,rfl⟩
        rintro ⟨_,_,⟨z,u,rfl,rfl⟩,rfl⟩
        exact ⟨z,u,rfl⟩
      · next b =>
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        constructor
        · rintro rfl
          exact ⟨_,_,Or.inl ⟨Bool.eq_false_iff.mpr b,rfl,rfl⟩,rfl⟩
        rintro ⟨k,s,u,rfl⟩
        rcases u with ⟨_,rfl,rfl⟩ | ⟨z,a,_⟩
        · rfl
        exact (b (seen z a)).elim
  · next no => simp [mt (recorded_iff ..).mpr no]


theorem completion_iff (v x t e u) :
    e ∈ stages v x t ∧ e.endedAt = some u ↔
    Facts x t ∧ State.ended ∈ Accepted.Completion.read v x.record t ∧
      u = point v x ∧ e = stage v x (some true) .ended := by
  rw [stages_iff]
  constructor
  · rintro ⟨⟨h,k,s,q,rfl⟩,a⟩
    simp only [stage] at a
    split at a
    · next b =>
      subst s
      cases Option.some.inj a
      cases v with
      | delivery =>
        rw [directTitle h]
        exact ⟨h,by simpa using q.2,rfl,by rw [q.1]⟩
      | decision r =>
        rcases q with ⟨_,_,bad⟩ | ⟨z,l,rfl,d⟩
        · contradiction
        have y := ((l.2.2.1).mp d.symm).2.1
        exact ⟨h,List.mem_map.mpr ⟨z,(Accepted.answer_iff ..).mpr l,d.symm⟩,rfl,by rw [y]⟩
    contradiction
  rintro ⟨h,a,rfl,rfl⟩
  refine ⟨⟨h,_,_,?_,rfl⟩,rfl⟩
  cases v with
  | delivery =>
    simp only [directTitle h,List.mem_cons,List.not_mem_nil,or_false] at a
    exact ⟨rfl,a⟩
  | decision r =>
    obtain ⟨z,m,b⟩ := List.mem_map.mp a
    have l := (Accepted.answer_iff ..).mp m
    exact Or.inr ⟨z,l,congrArg some ((l.2.2.1.mp b).2.1.symm),b.symm⟩

def Ends (v : Scope) (x : Transfer) (t : Moment) :=
  match v with
  | .delivery => x.record.otherGround = false ∧ x.time.through x.record.order.due = true
  | .decision r =>
    Accepted.Frame x.record t ∧ x.record.decision.what.finalReceipt.allows true = true ∧
    x.record.otherGround = false ∧ (x.time.through x.record.order.due = true ∨ r ≠ .quotation)

theorem ends_iff (v) (h : Facts x t) :
    State.ended ∈ Accepted.Completion.read v x.record t ↔ Ends v x t := by
  cases v with
  | delivery =>
    rw [Accepted.Completion.direct,h.proper]
    simp [Ends,show x.record.goods.act.time.through t = true from h.seen]
  | decision r =>
    rw [Accepted.Completion.confirmed,h.proper]
    cases r <;> simp [Ends,h.quality]

theorem dates {v e u} (a : e ∈ stages v x t) (b : e.endedAt = some u) :
    e.act = x.act ∧ e.acceptedAt = some u ∧
    e.late = x.record.order.due.earlier x.time ∧
    x.time.through u = true ∧ u.through t = true := by
  obtain ⟨h,m,rfl,rfl⟩ := (completion_iff ..).mp ⟨a,b⟩
  refine ⟨rfl,rfl,rfl,?_⟩
  cases v with
  | delivery => exact ⟨by simp [point,Moment.through],h.seen⟩
  | decision r =>
    obtain ⟨_,_,_,_,_,_,_,_,before,seen,_⟩ := ((Accepted.Completion.confirmed ..).mp m).1
    exact ⟨by simp [point,Transfer.time,Transfer.act,Moment.through,before],seen⟩

end Dogma.Repeat.NoticeService
