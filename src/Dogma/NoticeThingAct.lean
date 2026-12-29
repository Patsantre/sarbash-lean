import Dogma.PerformanceCompletion
import Dogma.PromiseDelivered
import Dogma.EndProtected





set_option autoImplicit false
namespace Dogma.Repeat.NoticeThing
open Personal.Promise

structure Transfer where
  file : Personal.File
  record : Accepted.File
  cause : Personal.End.Cause
  cover : Cover


  stopped : Option Moment

namespace Transfer
def act (x : Transfer) := x.record.goods.act
def time (x : Transfer) := x.act.time



def supported (b : Bond) : Bool :=
  match b.object with
  | .thing _ => b.units == 1
  | .work _ => true
  | _ => false

def Subject (b : Bond) :=
  (∃ j, b.object = .thing j ∧ b.units = 1) ∨ ∃ j, b.object = .work j

theorem subject_iff (b) : supported b = true ↔ Subject b := by
  cases e : b.object <;> simp [supported,Subject,e]



def completed (x : Transfer) :=
  x.cause == .paid && supported x.file.debt && x.record.order.claim == x.file.debt &&
  Natural.proper x.file x.time [x.act] &&
  decide (Accepted.State.ended ∈ Accepted.Completion.read .delivery x.record x.time)

def Own (x : Transfer) :=
  x.cause = .paid ∧ Subject x.file.debt ∧ x.record.order.claim = x.file.debt ∧
  Natural.History x.file x.time [x.act] ∧ x.record.otherGround = false ∧
  Quality.Exact .alternative x.record.order x.record.goods ∧
  x.record.goods.received = true ∧ x.record.faulty = false

theorem completed_iff (x : Transfer) : x.completed = true ↔ x.Own := by
  have here : x.record.goods.act.time.through x.time = true := by
    simp [time,act,Moment.through]
  simp only [completed,Own,Bool.and_eq_true,beq_iff_eq,subject_iff,Natural.history_iff,
    decide_eq_true_eq,Accepted.Completion.direct,here,true_and,Accepted.Proper,and_assoc]

theorem exactAct {x : Transfer} (h : x.Own) :
    Qualifies x.file.debt x.act ∧ x.act.what.units = x.file.debt.units ∧
    (Quality.inspect .alternative x.record.order x.record.goods).finished = true ∧
    Received x.file.debt x.time [x.act] x.file.debt.units := by
  obtain ⟨_,_,eq,_,_,a,r,_⟩ := h
  have fit : Qualifies x.file.debt x.act := eq ▸ a.1
  have size : x.act.what.units = x.file.debt.units := eq ▸ a.2.1
  refine ⟨fit,size,(Quality.complete_iff ..).mpr ⟨a,r⟩, (received_iff ..).mp ?_⟩
  simp [volume,(direct_iff ..).mpr fit,show x.act.time.through x.time = true by
    simp [time,Moment.through],size]



theorem fromRead (x : Transfer) (a : Natural.Terms) (k : Key) (loss : Option Nat) :
    x.Own ↔
      x.cause = .paid ∧ Subject x.file.debt ∧ x.record.order.claim = x.file.debt ∧
      Accepted.State.ended ∈ Accepted.Completion.read .delivery x.record x.time ∧
      ∃ z, Natural.read x.cover x.file x.time [x.act] a k loss = some z ∧
        Received x.file.debt x.time [x.act] x.file.debt.units ∧
        z.special = none ∧ z.account.openAmount = 0 ∧ z.account.extra = 0 := by
  constructor
  · intro h
    obtain ⟨p,s,b,hist,g,q,r,f⟩ := h
    have full := (exactAct (x:=x) ⟨p,s,b,hist,g,q,r,f⟩).2.2.2
    have read : ∃ z, Natural.read x.cover x.file x.time [x.act] a k loss = some z := by
      simp [Natural.read,(Natural.history_iff ..).mpr hist]
    obtain ⟨z,e⟩ := read
    have result := Natural.accepted _ _ _ _ _ _ _ _ _ e full (Nat.le_refl _)
    exact ⟨p,s,b,(Accepted.Completion.direct ..).mpr
      ⟨g,by simp [time,act,Moment.through],q,r,f⟩,z,e,full,by simpa using result⟩
  rintro ⟨p,s,b,endAt,z,e,_⟩
  obtain ⟨g,_,q⟩ := (Accepted.Completion.direct ..).mp endAt
  exact ⟨p,s,b,((Natural.read_iff ..).mp e).1,g,q⟩



def named (x : Transfer) :=
  x.cover.catalogue.filter (fun b => b.key == x.file.debt.key) == [x.file.debt]

def frame (x : Transfer) : Frame :=
  let c := x.cover
  ⟨c.guaranty,x.file.debt,
   Personal.included c.guaranty c.words c.catalogue c.agreements c.signed x.file,none,0,c.spent⟩



def live (x : Transfer) :=
  let c := x.cover
  let i := c.guaranty
  x.named && eligible x.frame && c.signed.earlier x.time &&
  decide (i.effectiveFrom ≤ x.time.day) && i.activeOn x.time.day && i.covers .damages &&
  (i.totalPaymentLimit.all fun n => decide (c.spent < n)) &&
  (x.stopped.all fun t => x.time.earlier t)

def Protected (x : Transfer) :=
  let c := x.cover
  let i := c.guaranty
  c.catalogue.filter (fun b => b.key == x.file.debt.key) = [x.file.debt] ∧
  Personal.Founded i ∧ Personal.included i c.words c.catalogue c.agreements c.signed x.file = true ∧
  x.file.debt.debtor = i.debtor ∧ x.file.debt.creditor = i.creditor ∧
  (i.scope = .specified x.file.debt.key ∨ i.scope = .allExistingAndFuture) ∧
  c.signed.earlier x.time = true ∧ i.effectiveFrom ≤ x.time.day ∧
  i.activeOn x.time.day = true ∧ i.covers .damages = true ∧
  (∀ n, i.totalPaymentLimit = some n → c.spent < n) ∧
  ∀ t, x.stopped = some t → x.time.earlier t = true

theorem live_iff (x : Transfer) : x.live = true ↔ x.Protected := by
  cases a : x.cover.guaranty.totalPaymentLimit <;> cases b : x.stopped <;>
    simp [live,Protected,named,threshold,frame,Option.all,a,b,and_assoc]

theorem priorStop (x : Transfer) (t : Moment) (ended : x.stopped = some t)
    (prior : t.through x.time = true) : ¬ x.Protected := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩
  have later := h t ended
  rw [Moment.before_iff] at later
  rw [Moment.through_iff] at prior
  omega

theorem otherCause (x : Transfer) (d : Personal.End.Other.Document)
    (e : x.cause = Personal.End.Other.cause d) : ¬ x.Own := by
  intro h
  have bad := e.symm.trans h.1
  cases d <;> contradiction

end Transfer
end Dogma.Repeat.NoticeThing
