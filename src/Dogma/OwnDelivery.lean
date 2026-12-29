import Dogma.CessionOwnCost
import Dogma.CessionFiction
import Dogma.CreditorWindow

set_option autoImplicit false







namespace Dogma.Cession.OwnDelivery
open Mail Defence Defence.Failure Redress

structure File where
  initial : Right
  box : Box
  trail : List (Item Action)
  act : Act
  id : Key
  event : DefaultTime.Block
  object : Object
  places : List Standard.Rule := []


def scene (f : File) (s : State) : DefaultTime.Case :=
  ⟨s.current.b, f.places, f.act.whenDue, [], [f.event], f.act.ready, f.act.noAlternative⟩

def snapshot (f : File) := review f.initial f.box f.act.whenDue f.trail


def principal (f : File) := (snapshot f).map (·.current.b)

def admissible (f : File) (s : State) (t : Moment) :=
  let a := f.act
  s.history.getLast? == some a.move && datesIn f.box a.whenDue s.history &&
    inOffice .informed s f.box (plea a) a.move.next a.whenDue &&
    priorDelivery f.box a.whenDue a.move && a.whenDue.through t &&
    s.current.b.deal == a.move.deal && s.current.b.object == f.object &&
    s.current.b.conduct == .doAct && s.current.terms.due.earlier a.whenDue &&
    a.whenDue.earlier a.ends && a.necessary && a.noAlternative &&
    f.event.fromTime == a.whenDue && f.event.cured.all (a.ends.through ·) &&
    Cooperate.current true (scene f s) f.event

def inspect (f : File) (t : Moment) : Option State :=
  (snapshot f).bind fun s => if admissible f s t then some s else none



def Notified (f : File) :=
  ∃ l ∈ f.box.letters, Concerns f.box.view f.act.move l ∧
    ∃ d, l.reached = some d ∧ l.sent.through d = true ∧ d.earlier f.act.whenDue = true

def Title (f : File) (s : State) :=
  s.history.getLast? = some f.act.move ∧
  (∀ m ∈ s.history, ConsistentDates f.box m f.act.whenDue) ∧
  Existing (plea f.act) s f.act.move.next f.act.whenDue ∧
  f.act.move.date.through f.act.whenDue = true ∧ Notified f

def Obstruction (f : File) (s : State) :=
  s.current.b.deal = f.act.move.deal ∧ s.current.b.object = f.object ∧
  s.current.b.conduct = .doAct ∧ s.current.terms.due.earlier f.act.whenDue = true ∧
  f.act.whenDue.earlier f.act.ends = true ∧ f.act.necessary = true ∧
  f.act.noAlternative = true ∧ f.event.fromTime = f.act.whenDue ∧
  (∀ d, f.event.cured = some d → f.act.ends.through d = true) ∧
  0 < s.current.b.units ∧ f.act.ready = true ∧
  DefaultTime.Current s.current.b f.act.whenDue f.event ∧
  DefaultTime.Violation (scene f s) f.event ∧
  Cooperate.eligible true (scene f s) f.event.response = true

def Facts (f : File) (t : Moment) (s : State) :=
  snapshot f = some s ∧ Title f s ∧ f.act.whenDue.through t = true ∧ Obstruction f s

theorem office {f s} (h : Title f s) :
    inOffice .informed s f.box (plea f.act) f.act.move.next f.act.whenDue = true := by
  obtain ⟨k,_,p,d,n⟩ := h
  have letter := Fiction.noticed ((Fiction.prior_iff ..).mpr n)
  exact (inOffice_iff ..).mpr ⟨p,rfl,_,k,rfl,d,Or.inr ((notified ..).mp letter)⟩

theorem title_iff (f : File) (s : State) :
    (s.history.getLast? = some f.act.move ∧
     (∀ m ∈ s.history, ConsistentDates f.box m f.act.whenDue) ∧
     inOffice .informed s f.box (plea f.act) f.act.move.next f.act.whenDue = true ∧
     priorDelivery f.box f.act.whenDue f.act.move = true) ↔ Title f s := by
  constructor
  · rintro ⟨k,q,o,n⟩
    obtain ⟨p,_,m,j,_,d,_⟩ := (inOffice_iff ..).mp o
    have eq := Option.some.inj (j.symm.trans k)
    subst m
    exact ⟨k,q,p,d,(Fiction.prior_iff ..).mp n⟩
  · intro h
    exact ⟨h.1,h.2.1,office h,(Fiction.prior_iff ..).mpr h.2.2.2.2⟩

private theorem behaviour (f : File) (s : State) :
    Cooperate.current true (scene f s) f.event = true ↔
      0 < s.current.b.units ∧ f.act.ready = true ∧
      DefaultTime.Current s.current.b f.act.whenDue f.event ∧
      DefaultTime.Violation (scene f s) f.event ∧
      Cooperate.eligible true (scene f s) f.event.response = true := by
  have pos : DefaultTime.openDebt (scene f s) = true ↔ 0 < s.current.b.units := by
    change (true && decide (0 < s.current.b.units)) = true ↔ _
    simp
  simp only [Cooperate.current,Bool.and_eq_true,pos,DefaultTime.active_iff,
    DefaultTime.violation_iff,and_assoc]
  rfl

theorem inspect_iff (f t s) : inspect f t = some s ↔ Facts f t s := by
  have ends : f.event.cured.all (f.act.ends.through ·) = true ↔
      ∀ d, f.event.cured = some d → f.act.ends.through d = true := by
    cases f.event.cured <;> simp [Option.all]
  have g (u) : admissible f u t = true ↔
      Title f u ∧ f.act.whenDue.through t = true ∧ Obstruction f u := by
    simp only [admissible,Bool.and_eq_true,beq_iff_eq,chainDates,ends,behaviour,
      ← title_iff,Obstruction,and_assoc]
  simp only [inspect,Option.bind_eq_some,Defects.if_result,Option.some.injEq,g,Facts]
  constructor
  · rintro ⟨u,r,h,rfl⟩
    exact ⟨r,h⟩
  · rintro ⟨r,h⟩
    exact ⟨s,r,h,rfl⟩

theorem parties {f t s} (h : Facts f t s) :
    f.event.creditor = f.act.move.next ∧ f.event.debtor = f.act.move.debtor ∧
    f.event.key = f.act.move.key ∧ f.event.deal = f.act.move.deal ∧
    f.event.fromTime = f.act.whenDue ∧ f.object = s.current.b.object := by
  obtain ⟨_,⟨_,_,⟨k,d,c,_⟩,_⟩,_,a,o,_,_,_,_,_,w,_,_,_,⟨i,j,l,m,_⟩,_⟩ := h
  exact ⟨l.trans c.symm,m.trans d.symm,i.trans k.symm,j.trans a,w,o.symm⟩

theorem preserved {f t s} (h : Facts f t s) :
    principal f = some s.current.b ∧
    Owes s.current.b f.act.move.debtor f.act.move.next .doAct f.object s.current.b.units ∧
    0 < s.current.b.units ∧ s.current.b.units + s.toHolder + s.toOthers = f.initial.b.units := by
  obtain ⟨r,⟨_,_,⟨_,d,c,_⟩,_⟩,_,_,o,g,_,_,_,_,_,_,p,_⟩ := h
  exact ⟨by simp [principal,r],⟨d.symm,c.symm,g,o,rfl⟩,p,(no_duplicate _ _ _ _ _ r).1⟩



theorem protectedUnit {f t s} (h : Facts f t s) (i : Nat) (hi : i < s.current.b.units) :
    let c := calendar s f.act
    Redress.Delay.openAt c i f.act.whenDue = true ∧
    Redress.Delay.prevents c i f.act.whenDue = true ∧
    Redress.Delay.creditor c i f.act.whenDue = true ∧
    Redress.Delay.lateDebt c i f.act.whenDue = false := by
  obtain ⟨_,_,_,_,_,_,_,e,_,n,_⟩ := h
  have op : Redress.Delay.openAt (calendar s f.act) i f.act.whenDue = true := by
    simp [Redress.Delay.openAt,calendar,hi]
  have p : Redress.Delay.prevents (calendar s f.act) i f.act.whenDue = true := by
    have pos := Nat.zero_lt_of_lt hi
    simp [Redress.Delay.prevents,calendar,Redress.Delay.affects,Redress.Delay.Part.fits,
      Redress.Delay.Part.covers,Redress.Delay.ongoing,e,n,pos,hi,
      show f.act.whenDue.through f.act.whenDue = true by simp [Moment.through_iff]]
  have q := Redress.Delay.excludes _ _ _ p
  exact ⟨op,p,q.2 op,q.1⟩


def canObject (f : File) (t : Moment) :=
  (inspect f t).isSome &&
    lodged .informed f.initial f.box f.trail (plea f.act) f.act.move.next f.act.whenDue t == some true

theorem object_iff (f t) : canObject f t = true ↔ ∃ s, Facts f t s := by
  constructor
  · intro h
    obtain ⟨k,_⟩ := (Bool.and_eq_true ..).mp h
    cases g : inspect f t with
    | none => simp [g] at k
    | some s => exact ⟨s,(inspect_iff ..).mp g⟩
  · rintro ⟨s,h⟩
    have l := (lodged_iff .informed f.initial f.box f.trail (plea f.act)
      f.act.move.next f.act.whenDue t).mpr
      ⟨s,h.1,h.2.2.1,by simp [plea,Moment.through_iff],office h.2.1⟩
    simp [canObject,(inspect_iff ..).mpr h,l]

end Dogma.Cession.OwnDelivery
