import Dogma.OwnDelivery
set_option autoImplicit false
namespace Dogma.Cession.OwnDelivery
open Mail Defence.Failure Redress
open Redress.Cooperate.Receiver (Matter)




def matter (f : File) (s : State) : Matter :=
  ⟨f.id,s.current.b,0,f.act.whenDue⟩

structure Record where
  subject : Matter
  proof : Cooperate.Defence



structure Estimate where
  cause : Matter
  loss : Loss
  valued : Moment

def checkRecord (f : File) (t : Moment) (d : Record) :=
  (inspect f t).bind fun s =>
    if d.subject == matter f s && !d.proof.close.any (·.earlier f.act.whenDue)
    then some s else none

def OnRecord (f : File) (t : Moment) (d : Record) (s : State) :=
  Facts f t s ∧ d.subject = matter f s ∧ d.proof.close.any (·.earlier f.act.whenDue) = false

theorem record_iff (f t d s) : checkRecord f t d = some s ↔ OnRecord f t d s := by
  simp only [checkRecord,Option.bind_eq_some,inspect_iff,Defects.if_result,Bool.and_eq_true,
    beq_iff_eq,Bool.not_eq_true',Option.some.injEq,OnRecord]
  constructor
  · rintro ⟨u,h,g,rfl⟩
    exact ⟨h,g⟩
  · rintro ⟨h,g⟩
    exact ⟨s,h,g,rfl⟩



def responsibility (f : File) (t : Moment) (d : Record) :=
  (checkRecord f t d).bind fun s => some
    (s.current.b.creditor,s.current.b.debtor,
      Cooperate.liable .all s.current.b t (evidenceFor f.act.whenDue d.proof))

def Burden (f : File) (t : Moment) (d : Record) (s : State) :=
  let e := Cooperate.exempt .all s.current.b t (d.proof.atEvent f.act.whenDue)
  e = .no ∨ e = .unknown ∧ Fault.locked d.proof.close t = true

def Finding (f : File) (t : Moment) (d : Record) (s : State) : Evidence → Prop
  | .yes => Burden f t d s
  | .no => Cooperate.Window.Supported f.act.whenDue t s.current.b d.proof
  | .unknown =>
    Cooperate.exempt .all s.current.b t (d.proof.atEvent f.act.whenDue) = .unknown ∧
    Fault.locked d.proof.close t = false
  | .conflict => Cooperate.exempt .all s.current.b t (d.proof.atEvent f.act.whenDue) = .conflict

theorem finding_iff (f t d s k) :
    Cooperate.liable .all s.current.b t (evidenceFor f.act.whenDue d.proof) = k ↔
    Finding f t d s k := by
  cases k with
  | yes => exact Cooperate.burden ..
  | no => exact Cooperate.Window.byDeadline ..
  | unknown | conflict =>
    unfold evidenceFor
    cases h : Cooperate.exempt .all s.current.b t (d.proof.atEvent f.act.whenDue) <;>
      cases c : Fault.locked d.proof.close t <;>
      simp only [Finding,Cooperate.liable,h,
        show (d.proof.atEvent f.act.whenDue).close = d.proof.close from rfl,c] <;> simp

theorem responsibility_iff (f t d p q k) :
    responsibility f t d = some (p,q,k) ↔
    ∃ s, OnRecord f t d s ∧ p = f.act.move.next ∧ q = f.act.move.debtor ∧ Finding f t d s k := by
  simp only [responsibility,Option.bind_eq_some,record_iff,Option.some.injEq,Prod.mk.injEq,finding_iff]
  apply exists_congr
  intro s
  apply and_congr_right
  intro h
  obtain ⟨_,⟨d0,c,_⟩,_⟩ := preserved h.1
  rw [c,d0,eq_comm (a := f.act.move.next),eq_comm (a := f.act.move.debtor)]

theorem liable_iff (f t d) :
    responsibility f t d = some (f.act.move.next,f.act.move.debtor,.yes) ↔
    ∃ s, OnRecord f t d s ∧ Burden f t d s := by
  simp only [responsibility_iff,Finding,true_and]

def measured (f : File) (t : Moment) (s : State) (x : Estimate) :=
  x.cause == matter f s && x.valued.inside x.loss.atTime t

def award (f : File) (t : Moment) (d : Record) (size : Option Estimate) : Option Bond :=
  (checkRecord f t d).bind fun s => size.bind fun x =>
    if measured f t s x then
      Cooperate.recover .all (calendar s f.act) 0 f.act.whenDue t d.proof x.loss
    else none



def Assessed (f : File) (t : Moment) (s : State) (x : Estimate) (z : Bond) :=
  x.cause = matter f s ∧ x.valued.inside x.loss.atTime t = true ∧
  Interest (Cooperate.reverse s.current.b f.act.whenDue) t x.loss ∧
  x.loss.id ≠ s.current.b.key ∧
  newDuty (Cooperate.reverse s.current.b f.act.whenDue) x.loss = z

theorem award_iff (f t d size z) : award f t d size = some z ↔
    ∃ s, OnRecord f t d s ∧ Burden f t d s ∧
      ∃ x, size = some x ∧ Assessed f t s x z := by
  simp only [award,Option.bind_eq_some,record_iff,Defects.if_result,measured,
    Bool.and_eq_true,beq_iff_eq,Cooperate.remedy]
  apply exists_congr
  intro s
  apply and_congr_right
  intro h
  have late := (protectedUnit h.1 0 (preserved h.1).2.2.1).2.2.1
  simp only [late,h.2.2,true_and,Assessed]
  constructor
  · rintro ⟨x,e,⟨p,v⟩,i,b,u,n⟩
    exact ⟨b,x,e,p,v,i,u,n⟩
  · rintro ⟨b,x,e,p,v,i,u,n⟩
    exact ⟨x,e,⟨p,v⟩,i,b,u,n⟩

theorem inverted {f t d size z} (h : award f t d size = some z) :
    responsibility f t d = some (f.act.move.next,f.act.move.debtor,.yes) ∧
    canObject f t = true ∧
    ∃ s x, principal f = some s ∧ size = some x ∧
      x.cause = d.subject ∧ x.cause.start = f.event.fromTime ∧
      x.loss.responsibleFor = f.event.creditor ∧ x.loss.victim = f.event.debtor ∧
      x.loss.linked = true ∧ 0 < x.loss.units ∧
      z.source = s.key ∧ z.key ≠ s.key ∧ z.deal = s.deal ∧
      Owes z f.act.move.next f.act.move.debtor .doAct (.money x.loss.currency) x.loss.units := by
  obtain ⟨s,q,b,x,e,p,_,⟨_,_,a,_,v,r,l,n⟩,k,rfl⟩ := (award_iff ..).mp h
  obtain ⟨g,⟨u,c,_⟩,_⟩ := preserved q.1
  obtain ⟨actor,victim,_,_,day,_⟩ := parties q.1
  exact ⟨(liable_iff ..).mpr ⟨s,q,b⟩,(object_iff ..).mpr ⟨s,q.1⟩,
    _,x,g,e,p.trans q.2.1.symm,(congrArg Matter.start p).trans day.symm,
    r.trans (c.trans actor.symm),v.trans (u.trans victim.symm),l,n,rfl,k,a,⟨c,u,rfl,rfl,rfl⟩⟩

theorem otherActor {f : File} (wrong : f.event.creditor ≠ f.act.move.next) (t d size) :
    canObject f t = false ∧ responsibility f t d = none ∧ award f t d size = none := by
  have out : inspect f t = none := by
    cases g : inspect f t with
    | none => rfl
    | some s => exact False.elim (wrong (parties ((inspect_iff ..).mp g)).1)
  simp [canObject,responsibility,award,checkRecord,out]

theorem noSize (f t d) : award f t d none = none := by
  simp [award]


structure Answer where
  performance : Option Bond
  objection : Bool
  liability : Option (Person × Person × Evidence)
  damages : Option Bond
  deriving Repr, DecidableEq

def evaluate (f : File) (t : Moment) (d : Record) (size : Option Estimate) : Answer :=
  ⟨if f.act.whenDue.through t then principal f else none,
   canObject f t,responsibility f t d,award f t d size⟩

theorem before {f : File} {t : Moment} (h : t.earlier f.act.whenDue = true) (d size) :
    evaluate f t d size = ⟨none,false,none,none⟩ := by
  have future : f.act.whenDue.through t = false := by
    rw [← Bool.not_eq_true,Moment.through_iff]
    rw [Moment.before_iff] at h
    omega
  have out : inspect f t = none := by
    cases g : inspect f t with
    | none => rfl
    | some s => exact False.elim (Bool.false_ne_true (future.symm.trans ((inspect_iff ..).mp g).2.2.1))
  simp [evaluate,canObject,responsibility,award,checkRecord,out,future]

end Dogma.Cession.OwnDelivery
