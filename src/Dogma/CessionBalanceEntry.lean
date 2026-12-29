import Dogma.CessionBalanceProof
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Cession.Bank.Remainder




structure File where
  rights : Placement
  order : Instruction
  payment : Posting
  now : Moment
  charge : Charge
  costView : Cost.Reading
  box : Mail.Box
  complete : Evidence
  deriving Repr

def direct (f : File) :=
  examine f.rights f.order f.payment f.now f.charge f.costView f.box

def entire (f : File) :=
  Whole.review f.rights f.order f.payment f.now f.charge f.costView f.box

inductive Aim where
  | specified
  | general (retained assigned : Nat)
  deriving Repr,DecidableEq

structure Position where
  payer : Person
  intended : Option Person
  received : Person
  retained : Nat
  assigned : Nat
  oldPaid : Nat
  newPaid : Nat
  unapplied : Nat
  originalField : Bool
  atBooking : Defence
  asOfNow : Defence
  deriving Repr,DecidableEq

def describe (f : File) (who : Person) (old new u w lost : Nat) (legacy : Bool) :=
  Position.mk f.payment.fromParty (owner f.rights f.order.number) who old new u w lost legacy
    (decideProof f.box f.rights.m f.payment.booked new f.complete)
    (decideProof f.box f.rights.m f.now new f.complete)

def fits (r : Whole.Range) (u w : Nat) :=
  decide (r.lowOld≤u ∧ u≤r.highOld ∧ u+w=r.effective)

def showAt (f : File) : Aim → Option Position
  | .specified => do
    let z ← direct f
    let y ← z.statement
    return describe f z.postedTo z.prior y.balance 0 y.credited y.unapplied z.waitForProof
  | .general u w => do
    let z ← entire f
    let r ← z.options
    if fits r u w then
      some (describe f z.recipient (z.before.prior.b.units-u) (z.before.acquired.b.units-w)
        u w r.unapplied z.waitForProof)
    else none

def Explains (f : File) (z : Position) : Aim → Prop
  | .specified => ∃ h y, direct f=some h ∧ h.statement=some y ∧
      z=describe f h.postedTo h.prior y.balance 0 y.credited y.unapplied h.waitForProof
  | .general u w => ∃ h r, entire f=some h ∧ h.options=some r ∧ Whole.represents r u w ∧
      z=describe f h.recipient (h.before.prior.b.units-u) (h.before.acquired.b.units-w)
        u w r.unapplied h.waitForProof

theorem show_iff (f k z) : showAt f k=some z ↔ Explains f z k := by
  cases k with
  | specified =>
    cases d : direct f with
    | none => simp [showAt,Explains,d]
    | some h => cases g : h.statement <;> simp [showAt,Explains,d,g,eq_comm]
  | general u w =>
    cases d : entire f with
    | none => simp [showAt,Explains,d]
    | some h =>
      cases g : h.options with
      | none => simp [showAt,Explains,d,g]
      | some r =>
        have sel : fits r u w=true ↔ Whole.represents r u w := by simp [fits,Whole.represents]
        have step : Explains f z (.general u w) ↔ fits r u w=true ∧ z=describe f h.recipient (h.before.prior.b.units-u) (h.before.acquired.b.units-w) u w r.unapplied h.waitForProof := by simp [Explains,d,g,sel]
        rw [step]
        simp only [showAt,d,g,bind,Option.bind]
        split
        · rename_i c; rw [and_iff_right c,Option.some.injEq,eq_comm]
        · rename_i c; simp [c]

theorem alternatives (f h r u w) (k : entire f=some h) (j : h.options=some r) :
    (∃ z, showAt f (.general u w)=some z) ↔ Whole.represents r u w := by
  simp [show_iff,Explains,k,j]

theorem accounted (f k z) (h : showAt f k=some z) :
    z.retained+z.assigned+z.oldPaid+z.newPaid=f.rights.r.b.units ∧
    z.oldPaid+z.newPaid+z.unapplied=f.payment.amount ∧
    owner f.rights f.payment.number=some z.received ∧
    z.intended=owner f.rights f.order.number ∧ z.payer=f.rights.m.debtor ∧
    z.assigned+z.newPaid=f.rights.bargain.quantity ∧
    z.originalField=Mail.wait f.box f.payment.booked f.rights.m ∧
    z.atBooking=decideProof f.box f.rights.m f.payment.booked z.assigned f.complete ∧
    z.asOfNow=decideProof f.box f.rights.m f.now z.assigned f.complete := by
  rw [show_iff] at h
  cases k with
  | specified =>
    obtain ⟨a,y,j,q,rfl⟩ := h
    unfold direct at j
    obtain ⟨p,v,w,_,_,o⟩ := principals _ _ _ _ _ _ _ _ _ j q
    obtain ⟨s,e,_,u,rfl⟩ := (examine_iff ..).mp j
    obtain ⟨l,_,_,rfl⟩ := (credited_iff ..).mp u
    have payer := ((booked_iff ..).mp l).2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨by simp only [describe]; omega,by simpa [describe] using w,
      o,rfl,payer,by simpa [describe,Nat.add_comm] using v,rfl,rfl,rfl⟩
  | general u w =>
    obtain ⟨a,r,j,q,d,rfl⟩ := h
    unfold entire at j
    obtain ⟨_,le,paid,total,o,_⟩ := Whole.conservation _ _ _ _ _ _ _ _ _ _ _ j q d
    obtain ⟨s,g,t,b,_,rfl⟩ := (Whole.review_iff ..).mp j
    have partsEq := (parts _ _ _ t).2.1
    simp only [Whole.wholePosting,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,and_assoc] at b
    have payer := b.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [Whole.calculate] at le
    exact ⟨total,paid,o,rfl,payer,by simp only [describe,Whole.calculate]; omega,rfl,rfl,rfl⟩

theorem divergence (f k z w a) (h : showAt f k=some z) (c : z.atBooking=.decided w a) :
    (w≠z.originalField ↔ ¬Heard f.box f.rights.m f.payment.booked ∧
      ¬Mail.Demand.Shown f.box f.payment.booked f.rights.m) ∧
    (w≠z.originalField → w=true ∧ z.originalField=false ∧ a=none) := by
  obtain ⟨_,_,_,_,_,_,r,v,_⟩ := accounted _ _ _ h
  rw [r]
  exact gap _ _ _ _ _ _ _ (v.symm.trans c)

theorem current (f k z d) (h : showAt f k=some z) :
    z.asOfNow=d ↔ Justified f.box f.rights.m f.now z.assigned f.complete d := by
  rw [(accounted _ _ _ h).2.2.2.2.2.2.2.2,decide_iff]

end Dogma.Cession.Bank.Remainder
