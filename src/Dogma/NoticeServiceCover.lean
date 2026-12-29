import Dogma.NoticeServiceAct
import Dogma.SuretyNotice
import Dogma.SuretyRefusal





set_option autoImplicit false
namespace Dogma.Repeat.NoticeService
open NoticeThing (Transfer)
open Personal

structure Change where
  prior : Bond
  agreement : Deal
  course : NewParty.Exact.Course
  membership : NewParty.Membership
  clock : Life.Surety.Clock
  before : List NewParty.Exact.Before
  replies : List NewParty.Exact.Answer

def Change.fits (c : Change) (x : Transfer) :=
  let n := c.course.notice
  let i := x.cover.guaranty
  c.prior.debtor != n.incoming && c.prior.debtor != i.surety &&
    c.prior.debtor != c.prior.creditor &&
    {c.prior with debtor := n.incoming} == x.file.debt &&
    n.security == i.id && n.person == i.surety && n.transfer == c.agreement &&
    x.cover.signed.earlier c.course.transfer && x.file.born.through c.course.transfer &&
    c.course.transfer.earlier x.time

def Change.Linked (c : Change) (x : Transfer) :=
  let n := c.course.notice
  let i := x.cover.guaranty
  c.prior.debtor ≠ n.incoming ∧ c.prior.debtor ≠ i.surety ∧
    c.prior.debtor ≠ c.prior.creditor ∧
    {c.prior with debtor := n.incoming} = x.file.debt ∧
    n.security = i.id ∧ n.person = i.surety ∧ n.transfer = c.agreement ∧
    x.cover.signed.earlier c.course.transfer = true ∧ x.file.born.through c.course.transfer = true ∧
    c.course.transfer.earlier x.time = true

theorem Change.fits_iff (c x) : Change.fits c x = true ↔ Change.Linked c x := by
  simp [fits,Linked,and_assoc]

def Change.status (c : Change) (x : Transfer) :=
  if c.fits x then
    NewParty.Exact.decision c.membership c.clock c.course x.time c.before c.replies
  else none

def Change.Agreed (c : Change) (x : Transfer) :=
  c.Linked x ∧ NewParty.Exact.Ordered c.course x.time ∧
    NewParty.Exact.Approval c.membership c.clock c.course x.time c.before c.replies

theorem Change.stays_iff (c x) : Change.status c x = some .stays ↔ Change.Agreed c x := by
  unfold status
  split
  · next h => simp [Agreed,(fits_iff ..).mp h,NewParty.Exact.result]
  · next h => simp [Agreed,mt (fits_iff ..).mpr h]

structure Offer where
  request : Refusal.Request
  denial : Refusal.Denial




def Offer.inPeriod (a : Offer) (x : Transfer) :=
  let p := a.request.offered
  let i := x.cover.guaranty
  p.uid != x.act.uid && x.file.born.through p.time && x.cover.signed.earlier p.time &&
    decide (i.effectiveFrom ≤ p.time.day) && i.activeOn p.time.day &&
    i.activeOn a.denial.when_.day && a.denial.when_.earlier x.time

def Offer.Prior (a : Offer) (x : Transfer) :=
  let p := a.request.offered
  let i := x.cover.guaranty
  p.uid ≠ x.act.uid ∧ x.file.born.through p.time = true ∧ x.cover.signed.earlier p.time = true ∧
    i.effectiveFrom ≤ p.time.day ∧ i.activeOn p.time.day = true ∧
    i.activeOn a.denial.when_.day = true ∧ a.denial.when_.earlier x.time = true

def Offer.Denied (a : Offer) (x : Transfer) :=
  Refusal.good x.file.debt x.cover.guaranty.surety a.request = true ∧
  a.denial.proposal = a.request.offered.uid ∧ a.denial.byWhom = x.file.debt.creditor ∧
  a.request.offered.time.earlier a.denial.when_ = true ∧ a.denial.when_.through x.time = true

def Offer.stopped (a : Offer) (x : Transfer) :=
  Refusal.stops x.file.debt x.cover.guaranty.surety a.request x.time [a.denial]

theorem Offer.prior_iff (a x) : Offer.inPeriod a x = true ↔ Offer.Prior a x := by
  simp [inPeriod,Prior,and_assoc]

theorem Offer.stopped_iff (a x) : Offer.stopped a x = true ↔ Offer.Denied a x := by
  simp [stopped,Refusal.stop_iff,Denied,Refusal.good,and_assoc]

inductive Background where
  | ordinary
  | replacement (c : Change)
  | proposal (a : Offer)



def status (x : Transfer) : Background → Option NewParty.Status
  | .ordinary => some .stays
  | .replacement c => c.status x
  | .proposal a =>
      if a.inPeriod x then some (if a.stopped x then .gone else .stays) else none

def Kept (x : Transfer) : Background → Prop
  | .ordinary => True
  | .replacement c => c.Agreed x
  | .proposal a => a.Prior x ∧ ¬ a.Denied x

theorem status_iff (x b) : status x b = some .stays ↔ Kept x b := by
  cases b with
  | ordinary => exact iff_of_true rfl trivial
  | replacement c => exact Change.stays_iff ..
  | proposal a =>
    simp only [status,Kept,← Offer.prior_iff,← Offer.stopped_iff]
    cases a.inPeriod x <;> cases a.stopped x <;> decide




def covered (x : Transfer) (b : Background) (u : Moment) :=
  x.live && status x b == some .stays && x.cover.guaranty.activeOn u.day &&
    x.stopped.all (fun w => u.earlier w)

def Protected (x : Transfer) (b : Background) (u : Moment) :=
  x.Protected ∧ Kept x b ∧ x.cover.guaranty.activeOn u.day = true ∧
    ∀ w, x.stopped = some w → u.earlier w = true

theorem covered_iff (x b u) : covered x b u = true ↔ Protected x b u := by
  cases h : x.stopped <;>
    simp [covered,Protected,Transfer.live_iff,status_iff,h,Option.all,and_assoc]

theorem atAct (x : Transfer) : Protected x .ordinary x.time ↔ x.Protected := by
  refine ⟨And.left,fun h => ⟨h,trivial,?_,?_⟩⟩
  · obtain ⟨_,_,_,_,_,_,_,_,a,_⟩ := h
    exact a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a⟩ := h
  exact a

theorem stoppedBefore (x b u w) (e : x.stopped = some w) (p : w.through u = true) :
    ¬ Protected x b u := by
  intro h
  have after := h.2.2.2 w e
  rw [Moment.before_iff] at after
  rw [Moment.through_iff] at p
  omega

end Dogma.Repeat.NoticeService
