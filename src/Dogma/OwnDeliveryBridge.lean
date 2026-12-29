import Dogma.OwnDeliveryLoss
set_option autoImplicit false
namespace Dogma.Cession.OwnDelivery
open Mail Defence Redress




private def Shape (s : State) :=
  {s.current.b with creditor := 0, units := 0}

private theorem shapeStep (b s x u) (h : next b s x = some u) : Shape u = Shape s := by
  unfold next at h
  split at h
  · contradiction
  cases e : x.what with
  | pass m c a =>
    simp only [e] at h
    split at h
    · obtain ⟨z,⟨_,_,_,_,_,_,_,_,_,eq,_⟩,_,rfl⟩ := (step_iff ..).mp h
      simp [Shape,eq]
    · contradiction
  | pay d =>
    simp only [e] at h
    split at h
    · contradiction
    · cases h
      rfl

private theorem shapeHistory {b s xs u} (h : History b s xs u) : Shape u = Shape s := by
  induction h with
  | empty => rfl
  | add _ _ _ _ _ g _ ih => exact ih.trans (shapeStep _ _ _ _ g)

theorem residual {f t s} (h : Facts f t s) :
    principal f = some {f.initial.b with
      creditor := f.act.move.next, units := f.initial.b.units - (s.toHolder + s.toOthers)} := by
  obtain ⟨g,⟨_,c,_⟩,_,balance⟩ := preserved h
  have same := shapeHistory ((Mail.checked ..).mp h.1).2
  have restore := congrArg (fun b : Bond =>
    {b with creditor := s.current.b.creditor, units := s.current.b.units}) same
  have amount : f.initial.b.units - (s.toHolder + s.toOthers) = s.current.b.units := by omega
  rw [amount,← c]
  exact g.trans (congrArg some restore)



def Allowed (f : File) (t : Moment) (d : Record) (size : Option Estimate) (a : Answer) :=
  (∀ b, a.performance = some b ↔
    let es := f.trail.filter (fun x => x.time.through f.act.whenDue)
    f.act.whenDue.through t = true ∧ Trace.Admissible es ∧
      ∃ s, History f.box (beginAt f.initial) es s ∧ s.current.b = b) ∧
  (a.objection = true ↔ ∃ s, Facts f t s) ∧
  (∀ p q k, a.liability = some (p,q,k) ↔
    ∃ s, OnRecord f t d s ∧ p = f.act.move.next ∧ q = f.act.move.debtor ∧ Finding f t d s k) ∧
  (∀ z, a.damages = some z ↔ ∃ s, OnRecord f t d s ∧ Burden f t d s ∧
    ∃ x, size = some x ∧ Assessed f t s x z)

theorem principal_iff (f b) : principal f = some b ↔
    let es := f.trail.filter (fun x => x.time.through f.act.whenDue)
    Trace.Admissible es ∧ ∃ s, History f.box (beginAt f.initial) es s ∧ s.current.b = b := by
  have map : principal f = ((snapshot f).bind fun s => some s.current.b) := by
    unfold principal
    cases snapshot f <;> rfl
  simp only [map,snapshot,Option.bind_eq_some,Mail.checked,Option.some.injEq,and_assoc,
    exists_and_left]

private theorem optEq {α : Type} {a b : Option α}
    (h : ∀ x, a = some x ↔ b = some x) : a = b := by
  cases a with
  | some x => exact ((h x).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some x => exact (h x).mpr rfl

theorem evaluate_iff (f t d size a) : evaluate f t d size = a ↔ Allowed f t d size a := by
  constructor
  · rintro rfl
    refine ⟨?_,object_iff f t,responsibility_iff f t d,award_iff f t d size⟩
    intro b
    simp only [evaluate,Defects.if_result,principal_iff]
  · obtain ⟨b,o,l,z⟩ := a
    rintro ⟨u,v,w,y⟩
    have B : (if f.act.whenDue.through t then principal f else none) = b := by
      apply optEq
      intro g
      rw [Defects.if_result,principal_iff]
      exact (u g).symm
    have O : canObject f t = o := Bool.eq_iff_iff.mpr ((object_iff ..).trans v.symm)
    have L : responsibility f t d = l := by
      apply optEq
      rintro ⟨p,q,k⟩
      exact (responsibility_iff ..).trans (w p q k).symm
    have Z : award f t d size = z := optEq fun g => (award_iff ..).trans (y g).symm
    rw [evaluate,B,O,L,Z]



theorem traceable {f t d p q k} (h : responsibility f t d = some (p,q,k)) :
    ∃ s l r, snapshot f = some s ∧ l ∈ f.box.letters ∧ l.about = f.act.move ∧
      l.addressed = q ∧ l.names = p ∧ l.about.key = s.current.b.key ∧
      l.about.deal = s.current.b.deal ∧ s.current.b.object = f.object ∧
      l.reached = some r ∧ l.sent.through r = true ∧ r.earlier f.event.fromTime = true ∧
      f.event.creditor = p ∧ f.event.debtor = q ∧
      d.subject.debt = s.current.b ∧ d.subject.start = f.event.fromTime := by
  obtain ⟨s,⟨a,b,_⟩,rfl,rfl,_⟩ := (responsibility_iff ..).mp h
  obtain ⟨actor,victim,_,_,day,obj⟩ := parties a
  obtain ⟨g,⟨_,_,⟨key,_⟩,_,l,m,⟨link,_,addr,name,_⟩,r,j,v,w⟩,_,deal,_⟩ := a
  exact ⟨s,l,r,g,m,link,addr,name,by rw [link]; exact key,by rw [link,deal],
    obj.symm,j,v,by rw [day]; exact w,actor,victim,by rw [b]; rfl,by rw [b,day]; rfl⟩



theorem interest_iff {f t s} (h : Facts f t s) (i) (hi : i < s.current.b.units) :
    ForcedUse.free .impossible (Failure.calendar s f.act) i f.act.whenDue = true ↔
      ∃ k, f.object = .money k := by
  obtain ⟨_,p,c,_⟩ := protectedUnit h i hi
  obtain ⟨_,⟨_,_,g,o,_⟩,_⟩ := preserved h
  rw [ForcedUse.feeExempt]
  rw [p,c]
  simp [Failure.calendar,g,o]



theorem nonCash {f t d s} (h : OnRecord f t d s)
    (kind : ∀ c, f.object ≠ .money c) (size : Option Estimate) :
    let a := evaluate f t d size
    a.performance = some s.current.b ∧ a.objection = true ∧
    (a.liability = some (f.act.move.next,f.act.move.debtor,.yes) ↔ Burden f t d s) ∧
    (∀ z, a.damages = some z ↔
      Burden f t d s ∧ ∃ x, size = some x ∧ Assessed f t s x z) ∧
    (∀ i, i < s.current.b.units →
      ForcedUse.free .impossible (Failure.calendar s f.act) i f.act.whenDue = false) := by
  have unique (u) (w : OnRecord f t d u) : u = s :=
    Option.some.inj (w.1.1.symm.trans h.1.1)
  refine ⟨by simp [evaluate,h.1.2.2.1,(preserved h.1).1],
    (object_iff ..).mpr ⟨s,h.1⟩,?_,?_,?_⟩
  · simp only [evaluate,liable_iff]
    exact ⟨fun ⟨u,w,b⟩ => unique u w ▸ b,fun b => ⟨s,h,b⟩⟩
  · intro z
    simp only [evaluate,award_iff]
    exact ⟨fun ⟨u,w,b⟩ => unique u w ▸ b,fun b => ⟨s,h,b⟩⟩
  · intro i hi
    rw [← Bool.not_eq_true,interest_iff h.1 i hi]
    exact fun ⟨c,eq⟩ => kind c eq

theorem cashGate {f t s} (h : Facts f t s) :
    Failure.supports .informed s f.box f.act = Foreign.money f.object := by
  obtain ⟨_,a,_,_,o,g,r,y,n,w,_,_,p,u,_⟩ := h
  simp [Failure.supports,a.1,(chainDates ..).mpr a.2.1,office a,r,y,
    Foreign.cashBond,g,o,p,n,w,u]



theorem compareCash {f t d s x} (h : OnRecord f t d s) (m : measured f t s x = true) :
    Failure.issue .informed f.initial f.box f.trail f.act t d.proof x.loss =
      if Foreign.money f.object then award f t d (some x) else none := by
  have r := h.1.1
  unfold snapshot at r
  simp only [Failure.issue,r,Option.bind,cashGate h.1,Failure.evidenceFor,
    Cooperate.Window.sameWindow,award,(record_iff ..).mpr h,m,if_true]


theorem onAward {f t d x z} (h : award f t d (some x) = some z) :
    (Failure.issue .informed f.initial f.box f.trail f.act t d.proof x.loss = some z ↔
      ∃ k, f.object = .money k) ∧
    (Failure.issue .informed f.initial f.box f.trail f.act t d.proof x.loss = none ↔
      ∀ k, f.object ≠ .money k) := by
  obtain ⟨s,r,_,a,e,j,k,_⟩ := (award_iff ..).mp h
  cases e
  rw [compareCash r (show measured f t s x = true by simp [measured,j,k]),h]
  have neg : (∀ k, f.object ≠ .money k) ↔ ¬ ∃ k, f.object = .money k := by simp
  rw [neg,← Foreign.money_iff]
  cases Foreign.money f.object <;> simp



def fromEvidence (f : OwnDelivery.File) (t : Moment) (x : Cooperate.Receiver.File) :=
  (inspect f t).bind fun s =>
    if x.issue == matter f s && Cooperate.Receiver.valid x (Failure.calendar s f.act) t
    then some (Record.mk x.issue (Cooperate.Receiver.reply x t))
    else none

theorem fromEvidence_iff (f t x d) : fromEvidence f t x = some d ↔
    ∃ s, Facts f t s ∧ x.issue = matter f s ∧
      Cooperate.Receiver.Linked x (Failure.calendar s f.act) t ∧
      d = ⟨x.issue,Cooperate.Receiver.reply x t⟩ := by
  simp only [fromEvidence,Option.bind_eq_some,inspect_iff,Defects.if_result,Bool.and_eq_true,
    beq_iff_eq,Cooperate.Receiver.valid_iff,Option.some.injEq,and_assoc,eq_comm (a := d)]

theorem byEvidence {f t x d} (h : fromEvidence f t x = some d) :
    responsibility f t d = some (f.act.move.next,f.act.move.debtor,Cooperate.Receiver.state x t) ∧
    (responsibility f t d = some (f.act.move.next,f.act.move.debtor,.no) ↔
      (Cooperate.Receiver.bad x.owner (Cooperate.Receiver.k x t) = false ∧
        Cooperate.Receiver.support x.owner (Cooperate.Receiver.k x t)) ∧
      ∀ r ∈ x.roster, Cooperate.Receiver.bad r.proof (Cooperate.Receiver.k x t) = false ∧
        Cooperate.Receiver.support r.proof (Cooperate.Receiver.k x t)) := by
  obtain ⟨s,a,q,u,rfl⟩ := (fromEvidence_iff ..).mp h
  have stamp : x.issue.start = f.act.whenDue := congrArg Cooperate.Receiver.Matter.start q
  have cut : x.close.any (·.earlier f.act.whenDue) = false := by
    have inside := u.2.2.2.1
    rw [stamp] at inside
    cases e : x.close with
    | none => rfl
    | some v =>
      simp [Cooperate.Receiver.k,Fault.record,e,Moment.through_iff] at inside
      rw [Option.any,← Bool.not_eq_true,Moment.before_iff]
      split at inside <;> omega
  have r : OnRecord f t ⟨x.issue,Cooperate.Receiver.reply x t⟩ s := ⟨a,q,cut⟩
  have same := Cooperate.Receiver.replyUnchanged _ _ _ u
  rw [stamp] at same
  obtain ⟨_,⟨v,c,_⟩,_⟩ := preserved a
  constructor
  · apply (responsibility_iff ..).mpr
    refine ⟨s,r,rfl,rfl,(finding_iff ..).mp ?_⟩
    simp only [Failure.evidenceFor,same,Cooperate.Receiver.state,u.1]
    rfl
  · rw [← Cooperate.Receiver.allTimely _ _ _ u]
    simp only [responsibility,(record_iff ..).mpr r,Option.bind,Option.some.injEq,
      Prod.mk.injEq,v,c,true_and,Failure.evidenceFor,same,Cooperate.Receiver.state,u.1]
    rfl

end Dogma.Cession.OwnDelivery
