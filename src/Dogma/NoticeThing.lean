import Dogma.NoticeThingAct
import Dogma.DischargeMoment




set_option autoImplicit false
namespace Dogma.Repeat.NoticeThing
open Revision

inductive Input where
  | money (report : Integrated.Report) (row : Life.EventId)
  | handover (x : Transfer)



inductive Notice where
  | cash (d : Repeat.Duty) (creditor : Person) (issued : Life.Event)
  | goods (b : Bond) (act : Item Delivery) (surety : Person) (instrument : Key)
  deriving Repr, DecidableEq

def Transfer.notice (x : Transfer) :=
  Notice.goods x.file.debt x.act x.cover.guaranty.surety x.cover.guaranty.id

def completion : Input → Option Notice
  | .money z n => do
    let d ← discharge z n
    let c ← z.answer.principal.security.contract
    return .cash d z.answer.principal.book.terms.creditor c.issued
  | .handover x => if x.completed then some x.notice else none

def inForce : Input → Notice → Bool
  | .money z _, .cash d .. => activeBefore z d
  | .handover x, .goods .. => x.live
  | _, _ => false

def duty (i : Input) :=
  (completion i).bind fun d => if inForce i d then some d else none

def OwnPerformance : Input → Notice → Prop
  | .money z n, .cash d k u =>
    PaidSelf z n d ∧ k = z.answer.principal.book.terms.creditor ∧
    ∃ c, z.answer.principal.security.contract = some c ∧ u = c.issued
  | .handover x, d => x.Own ∧ d = x.notice
  | _, _ => False

def SecuredBefore : Input → Notice → Prop
  | .money z _, .cash d .. => ProtectedDischarge z d
  | .handover x, .goods .. => x.Protected
  | _, _ => False

theorem completion_iff (i d) : completion i = some d ↔ OwnPerformance i d := by
  cases i with
  | money z n =>
    cases d <;> simp only [completion,bind,Option.bind_eq_some,discharge_iff,OwnPerformance,
      pure,Option.some.injEq,Notice.cash.injEq]
    · constructor
      · rintro ⟨_,h,c,e,rfl,rfl,rfl⟩
        exact ⟨h,rfl,c,e,rfl⟩
      rintro ⟨h,rfl,c,e,rfl⟩
      exact ⟨_,h,c,e,rfl,rfl,rfl⟩
    · simp
  | handover x =>
    change (if x.completed then some x.notice else none) = some d ↔ x.Own ∧ d = x.notice
    by_cases h : x.completed = true
    · rw [if_pos h,Option.some.injEq,and_iff_right ((Transfer.completed_iff x).mp h),eq_comm]
    rw [if_neg h]
    simp [mt (Transfer.completed_iff x).mpr h]

theorem inForce_iff (i d) : inForce i d = true ↔ SecuredBefore i d := by
  cases i <;> cases d <;> simp [inForce,SecuredBefore,active_iff,Transfer.live_iff]

theorem duty_iff (i d) :
    duty i = some d ↔ OwnPerformance i d ∧ SecuredBefore i d := by
  rw [duty,←completion_iff,←inForce_iff]
  cases completion i with
  | none => simp
  | some e =>
    by_cases h : e = d
    · subst e
      cases f : inForce i d <;> simp [f]
    cases inForce i e <;> simp [h]

theorem handover_iff (x d) :
    duty (.handover x) = some d ↔ x.Own ∧ x.Protected ∧ d = x.notice := by
  rw [duty_iff,OwnPerformance]
  constructor
  · rintro ⟨⟨a,rfl⟩,g⟩
    exact ⟨a,g,rfl⟩
  rintro ⟨a,g,rfl⟩
  exact ⟨⟨a,rfl⟩,g⟩



theorem fromAct_iff (x : Transfer) :
    duty (.handover x) = some x.notice ↔
      x.cause = .paid ∧ Transfer.Subject x.file.debt ∧ x.record.order.claim = x.file.debt ∧
      x.file.born.through x.time = true ∧
      Accepted.State.ended ∈ Accepted.Completion.read .delivery x.record x.time ∧
      x.Protected := by
  rw [handover_iff,Accepted.Completion.direct]
  have here : x.record.goods.act.time.through x.time = true := by
    simp [Transfer.time,Transfer.act,Moment.through]
  constructor
  · rintro ⟨⟨c,s,b,hist,g,q⟩,p,_⟩
    exact ⟨c,s,b,hist.2.2.2.1,⟨g,here,q⟩,p⟩
  rintro ⟨c,s,b,born,⟨g,_,q⟩,p⟩
  have fit : Qualifies x.file.debt x.act := b ▸ q.1.1
  have size : x.act.what.units = x.file.debt.units := b ▸ q.1.2.1
  have parties : x.file.debt.debtor ≠ x.file.debt.creditor := by
    obtain ⟨_,founded,_,d,k,_⟩ := p
    rw [d,k]
    exact Ne.symm founded.2.2.1
  have hist : Personal.Promise.Natural.History x.file x.time [x.act] := by
    refine ⟨fit.2.2.1.2.2.1,parties,size ▸ fit.2.2.2,born,
      (Trace.ordered_iff ..).mp rfl,?_⟩
    intro y m
    have e : y = x.act := by simpa using m
    exact e.symm ▸ (show Qualifies x.file.debt x.act ∧ x.file.born.through x.act.time = true ∧
      x.act.time.through x.time = true from ⟨fit,born,here⟩)
  exact ⟨⟨c,s,b,hist,g,q⟩,p,rfl⟩



theorem prior_iff (x : Transfer) (a : Personal.Promise.Natural.Terms) (k : Key)
    (loss : Option Nat) :
    duty (.handover x) = some x.notice ↔
      x.cause = .paid ∧ Transfer.Subject x.file.debt ∧ x.record.order.claim = x.file.debt ∧
      Accepted.State.ended ∈ Accepted.Completion.read .delivery x.record x.time ∧
      (∃ z, Personal.Promise.Natural.read x.cover x.file x.time [x.act] a k loss = some z) ∧
      x.Protected := by
  rw [handover_iff]
  constructor
  · rintro ⟨u,g,_⟩
    obtain ⟨c,s,b,p,z,e,_⟩ := (Transfer.fromRead x a k loss).mp u
    exact ⟨c,s,b,p,⟨z,e⟩,g⟩
  rintro ⟨c,s,b,p,⟨z,e⟩,g⟩
  have hist := ((Personal.Promise.Natural.read_iff ..).mp e).1
  obtain ⟨w,_,r⟩ := (Accepted.Completion.direct ..).mp p
  exact ⟨⟨c,s,b,hist,w,r⟩,g,rfl⟩

theorem identities {x d} (h : duty (.handover x) = some d) :
    x.act.deal = x.file.debt.deal ∧ x.act.what.forKey = x.file.debt.key ∧
    x.act.what.giver = x.cover.guaranty.debtor ∧
    x.act.what.recipient = x.cover.guaranty.creditor ∧
    x.act.what.object = x.file.debt.object ∧ x.act.what.units = x.file.debt.units ∧
    d = .goods x.file.debt x.act x.cover.guaranty.surety x.cover.guaranty.id := by
  obtain ⟨u,⟨_,_,_,deb,cre,_⟩,rfl⟩ := (handover_iff ..).mp h
  obtain ⟨⟨v,b,⟨r,s,_,o,_⟩,_⟩,q,_⟩ := Transfer.exactAct u
  exact ⟨v,b,r.symm.trans deb,s.symm.trans cre,o.symm,q,rfl⟩

theorem stopped (x : Transfer) (t : Moment) (e : x.stopped = some t)
    (beforeAct : t.through x.time = true) : duty (.handover x) = none := by
  have h := mt (Transfer.live_iff x).mp (Transfer.priorStop x t e beforeAct)
  simp [duty,inForce,completion,Transfer.notice,h]

theorem anotherEnd (x : Transfer) (doc : Personal.End.Other.Document)
    (title : x.cause = Personal.End.Other.cause doc) : duty (.handover x) = none := by
  simp [duty,completion,Transfer.completed_iff,Transfer.otherCause x doc title]



theorem paidSelf_iff (z n d) :
    (∃ k u, completion (.money z n) = some (.cash d k u)) ↔ PaidSelf z n d := by
  constructor
  · rintro ⟨k,u,h⟩
    exact ((completion_iff ..).mp h).1
  intro p
  obtain ⟨c,_,_,_,e,_⟩ := id p
  exact ⟨_,c.issued,(completion_iff ..).mpr ⟨p,rfl,c,e,rfl⟩⟩

theorem money_iff (z n d k u) :
    duty (.money z n) = some (.cash d k u) ↔
      Repeat.duty z n = some d ∧ k = z.answer.principal.book.terms.creditor ∧
      ∃ c, z.answer.principal.security.contract = some c ∧ u = c.issued := by
  simp only [duty_iff,OwnPerformance,SecuredBefore,Repeat.duty_iff,Required]
  exact ⟨fun ⟨⟨p,q⟩,g⟩ => ⟨⟨p,g⟩,q⟩,fun ⟨⟨p,g⟩,q⟩ => ⟨⟨p,q⟩,g⟩⟩

theorem money_both (z n d) :
    (∃ k u, duty (.money z n) = some (.cash d k u)) ↔
      PaidSelf z n d ∧ ProtectedDischarge z d := by
  constructor
  · rintro ⟨k,u,h⟩
    exact (Repeat.duty_iff ..).mp ((money_iff ..).mp h).1
  rintro ⟨p,g⟩
  obtain ⟨k,u,e⟩ := (paidSelf_iff ..).mpr p
  exact ⟨k,u,(duty_iff ..).mpr ⟨(completion_iff ..).mp e,g⟩⟩

def forget : Notice → Option Repeat.Duty
  | .cash d .. => some d
  | .goods .. => none

theorem conservative (z n) :
    (duty (.money z n)).bind forget = Repeat.duty z n := by
  have eq (d) : (duty (.money z n)).bind forget = some d ↔ Repeat.duty z n = some d := by
    rw [Repeat.duty_iff,Required,←money_both]
    cases duty (.money z n) with
    | none => simp
    | some r => cases r <;> simp [forget]
  cases v : Repeat.duty z n with
  | some d => exact (eq d).mpr v
  | none =>
    cases h : (duty (.money z n)).bind forget with
    | none => rfl
    | some d => rw [(eq d).mp h] at v; contradiction

def strictMoney (i : Integrated.Request) (n : Life.EventId) :=
  (Integrated.evaluate i Integrated.strict).map fun z => duty (.money z n)

theorem strict_iff (i n d) :
    (∃ k u, strictMoney i n = .ok (some (.cash d k u))) ↔
    ∃ z, Integrated.Recorded i z ∧ z.passes Integrated.strict = true ∧
      PaidSelf z n d ∧ ProtectedDischarge z d ∧ Immediate.Termination.Effect z n d := by
  constructor
  · rintro ⟨k,u,h⟩
    unfold strictMoney at h
    cases e : Integrated.evaluate i Integrated.strict with
    | error => simp [e,Except.map] at h
    | ok z =>
      simp only [e,Except.map,Except.ok.injEq] at h
      obtain ⟨p,q⟩ := (money_both ..).mp ⟨k,u,h⟩
      exact ⟨z,(Integrated.graph.mp e).1,(Integrated.graph.mp e).2,p,q,
        Immediate.Termination.extinct _ _ _ p⟩
  rintro ⟨z,r,v,p,g,_⟩
  obtain ⟨k,u,h⟩ := (money_both ..).mpr ⟨p,g⟩
  exact ⟨k,u,by simp [strictMoney,Integrated.graph.mpr ⟨r,v⟩,Except.map,h]⟩

end Dogma.Repeat.NoticeThing
