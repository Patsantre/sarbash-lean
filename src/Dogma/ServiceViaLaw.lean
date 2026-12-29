import Dogma.ThirdInKindRights

set_option autoImplicit false




namespace Dogma.ServiceViaLaw
open Replacement InnerGift GiftSeries

structure Input where
  book : Book
  q : Request
  completed : Option (Item Delivery) := none


def original (b : Book) (q : Request) : Input := ⟨b,q,none⟩

def Service (q : Request) := ∃ k, q.f.bond.object = .service k

def evidence (i : Input) : Bool :=
  match i.completed with
  | none => ThirdInKind.supportedObject i.q.f.bond.object
  | some e => (match i.q.f.bond.object with | .service _ => true | _ => false) &&
      e == i.q.receipt

def Evidence (i : Input) : Prop :=
  match i.completed with
  | none => ThirdInKind.Goods i.q ∨ ThirdInKind.Money i.q
  | some e => Service i.q ∧ e = i.q.receipt

theorem evidence_iff (i) : evidence i = true ↔ Evidence i := by
  unfold evidence Evidence
  cases i.completed with
  | none => exact ThirdInKind.kinds _
  | some e =>
    unfold Service
    cases i.q.f.bond.object <;> simp



def accepted (i : Input) :=
  let q := i.q
  evidence i && i.book.principal == q.f.bond && q.receipt == q.f.act &&
    q.f.act.time.through q.cut && Trace.ordered (i.book.history ++ [q.f.act]) &&
    EventKeys.disjoint i.book.history (Actor.opened q.f.t.frame) &&
    clear (ThirdInKind.external q)

structure Accepted (i : Input) : Prop where
  done : Evidence i
  debt : i.book.principal = i.q.f.bond
  receipt : i.q.receipt = i.q.f.act
  seen : i.q.f.act.time.through i.q.cut = true
  ordered : Trace.Admissible (i.book.history ++ [i.q.f.act])
  distinct : ∀ e ∈ i.book.history, ∀ z ∈ Actor.opened i.q.f.t.frame, e.uid ≠ z.uid
  performed : Executed i.q.f
  size : Size i.q.f
  sound : i.q.f.t.elsewhereDefective = false
  parties : i.q.f.bond.debtor ≠ i.q.f.bond.creditor
  intact : i.q.f.t.frame.intact = true

theorem accepted_iff (i) : accepted i = true ↔ Accepted i := by
  simp only [accepted,Bool.and_eq_true,beq_iff_eq,evidence_iff,Trace.ordered_iff,
    EventKeys.disjoint_iff,clear_iff,ThirdInKind.external_iff,and_assoc]
  exact ⟨fun ⟨k,d,r,t,h,j,e,s,w,a,l⟩ => ⟨k,d,r,t,h,j,e,s,w,a,l⟩,
    fun u => ⟨u.done,u.debt,u.receipt,u.seen,u.ordered,u.distinct,u.performed,
      u.size,u.sound,u.parties,u.intact⟩⟩

theorem original_iff (b q) :
    Accepted (original b q) ↔ ThirdInKind.Observed (outside b) q := by
  rw [← accepted_iff,← ThirdInKind.check_iff]
  rfl

variable {i : Input}



theorem completed_act (h : Accepted i) (s : Service i.q) :
    i.completed = some i.q.f.act ∧ i.q.f.received = true ∧
    i.q.receipt.deal = i.book.principal.deal ∧
    i.q.receipt.what.forKey = i.book.principal.key ∧
    Owes i.book.principal i.book.principal.debtor i.q.receipt.what.recipient
      .doAct i.q.receipt.what.object i.book.principal.units ∧
    i.q.receipt.what.giver ≠ i.book.principal.debtor ∧
    i.q.receipt.what.giver ≠ i.book.principal.creditor ∧
    0 < i.q.receipt.what.units ∧ i.q.receipt.what.units ≤ i.book.principal.units := by
  have d := h.done
  have w : i.completed = some i.q.receipt := by
    unfold Evidence at d
    cases x : i.completed with
    | none =>
      rw [x] at d
      obtain ⟨k,o⟩ := s
      rcases d with ⟨j,a⟩ | ⟨j,a⟩ <;> rw [o] at a <;> contradiction
    | some e =>
      rw [x] at d
      exact congrArg some d.2
  rw [w,h.receipt,h.debt]
  obtain ⟨o,⟨⟨a,b,c,n⟩,l⟩,y⟩ := h.performed
  exact ⟨rfl,y,a,b,c,o.1,o.2.2,n,l⟩

def balanceAfter (i : Input) : Option GiftSeries.Account :=
  if accepted i then
    some (subtract (outside i.book) i.q (i.book.principal.units - i.q.f.paid))
  else none

theorem balance_iff (i a) : balanceAfter i = some a ↔
    Accepted i ∧ a.history = i.book.history ++ [i.q.receipt] ∧
    ∃ n, n + i.q.receipt.what.units = i.book.principal.units ∧
      a.principal = {i.book.principal with units := n} := by
  unfold balanceAfter
  split
  · next yes =>
    have h := (accepted_iff _).mp yes
    have le : i.q.f.paid ≤ i.book.principal.units := h.debt.symm ▸ (paid_bounds _ h.performed).2
    rw [h.receipt,← paid _ h.performed]
    constructor
    · rintro k
      cases k
      exact ⟨h,rfl,_,Nat.sub_add_cancel le,rfl⟩
    rintro ⟨_,j,n,m,r⟩
    have eq : i.book.principal.units - i.q.f.paid = n := by omega
    rw [eq]
    cases a
    simp only at j r
    subst_vars
    rfl
  · next no => simp [← accepted_iff,no]

theorem actual_receipt (h : Accepted i) (place : Key) :
    Instalments.actual (Foreign.parts i.q.f.t) ⟨i.q.f.t.frame.asDebtor,place,i.q.f.received⟩
      i.q.cut = Foreign.residual i.q.f.t i.q.f.received ∧
    (Foreign.residual i.q.f.t i.q.f.received).openAmount =
      i.book.principal.units - i.q.receipt.what.units := by
  rw [actual _ h.performed h.size,h.seen,if_pos rfl,h.debt,h.receipt,← paid _ h.performed]
  exact ⟨rfl,rfl⟩

theorem no_replay {a} (u : balanceAfter i = some a) (j : Input)
    (past : j.book.history = a.history) (same : j.q.f.act.uid = i.q.receipt.uid) :
    ¬ Accepted j := by
  intro h
  have m : i.q.receipt ∈ j.book.history := by
    rw [past,((balance_iff ..).mp u).2.1]
    exact Joint.append.mpr (.inr (.head _))
  exact (fresh h.ordered _ m).1 same.symm



def intake (q : Request) := Foreign.PartialDefence.assess q.parties q.f.t

theorem intake_iff (h : Accepted i) (v) :
    intake i.q = v ↔ Foreign.PartialDefence.Law i.q.parties i.q.f.t v :=
  Foreign.PartialDefence.assess_iff _ _ ⟨h.parties,h.intact,h.performed.1,
    h.performed.2.1,h.size⟩ v

theorem personal (h : Accepted i) {s} (m : s ∈ i.q.f.t.selectPerson) :
    intake i.q = .mayRefuse ∧ Foreign.must i.q.parties i.q.f.t = false ∧
    (Foreign.PartialDefence.reply i.q.parties i.q.f.t (some .accept)).authorized = some true ∧
    i.q.f.received = true :=
  ⟨(intake_iff h _).mpr (.inl ⟨s,m⟩),Foreign.personal _ _ _ m,
    (Foreign.PartialDefence.acceptance_iff ..).mpr ⟨h.sound,.inr ⟨s,m⟩⟩,h.performed.2.2⟩

end Dogma.ServiceViaLaw
