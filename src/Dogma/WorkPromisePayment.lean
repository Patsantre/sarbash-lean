import Dogma.WorkPromise



set_option autoImplicit false
namespace Dogma.Personal.WorkPromise
open Promise Routes.Tape
open Routes.Choice.Path

structure Payment where
  event : Item Delivery
  part : Obligations.Surety.Component
  funding : Cession.Funding
  deriving DecidableEq

def packet (h : Claim) : Routes.Choice.Packet :=
  ⟨h.debt,h.workDue,h.cut,none,none⟩

def note (p : Payment) : Item Marked.Note :=
  ⟨p.event.uid,p.event.deal,p.event.time,⟨p.part,.onBail p.event.what⟩⟩


def book (c : Cover) (h : Claim) (p : Payment) (t : Moment) :=
  if p.event.time.through t &&
     p.funding == .surety h.debt.principal c.guaranty.surety
  then Marked.hear c (packet h) t [note p] else none

def Paid (c : Cover) (h : Claim) (p : Payment) (t : Moment) :=
  p.event.time.through t = true ∧
  p.funding = .surety h.debt.principal c.guaranty.surety ∧
  p.part = .damages ∧ p.event.deal = h.debt.principal.deal ∧
  h.cut.earlier p.event.time = true ∧
  c.guaranty.activeOn p.event.time.day = true ∧
  p.event.what.forKey = c.guaranty.id ∧
  p.event.what.giver = c.guaranty.surety ∧
  p.event.what.recipient = c.guaranty.creditor ∧
  p.event.what.object = .money h.debt.currency ∧ 0 < p.event.what.units


def credited (c : Cover) (h : Claim) (p : Payment) :=
  min (ceiling c h) p.event.what.units

def Accounted (c : Cover) (h : Claim) (p : Payment) (w : Balance) :=
  w.debt.face + credited c h p = h.debt.due ∧
  w.debt.free + credited c h p = ceiling c h ∧
  w.excessD = 0 ∧ w.excessP + credited c h p = p.event.what.units

theorem counted {c h q} (ok : ask c h = some q) (p : Payment) (w : Balance) :
    Course (start h.debt q) [.suretyPaid p.event.what.units] w ↔
      Accounted c h p w := by
  have le : ceiling c h ≤ h.debt.due := Nat.min_le_left ..
  obtain ⟨_,_,_,rfl⟩ := (ask_iff ..).mp ok
  obtain ⟨⟨f,g⟩,u,v⟩ := w
  simp only [←course,applyAll,add,start,Option.bind,Option.some.injEq,
    Balance.mk.injEq,Routes.Position.mk.injEq,Nat.min_eq_right le,Accounted,credited]
  omega

theorem book_iff {c h q} (ok : ask c h = some q) (p t w) :
    book c h p t = some w ↔ Paid c h p t ∧ Accounted c h p w := by
  obtain ⟨⟨_,rt,dif,_,_,_,_,_,part,_⟩,rc⟩ := prior ok
  have acc := counted ok p w
  obtain ⟨_,_,_,rfl⟩ := (ask_iff ..).mp ok
  unfold book
  split
  · rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨time,ground⟩ := test
    have singleton : Marked.seen t [note p] = [note p] := by
      simp [Marked.seen,note,time]
    have ea : h.cut.earlier p.event.time=true → h.cut.through t=true := by
      rw [Moment.through_iff] at time
      rw [Moment.before_iff,Moment.through_iff]
      omega
    simp only [Marked.allowed,Marked.entries,Marked.history,singleton]
    simp only [List.map,
      ←Trace.ordered_iff,Trace.ordered,List.all_nil,packet,rc,Option.some.injEq,
      exists_eq_left',rt,dif,List.mem_cons,List.not_mem_nil,or_false,forall_eq,Routes.Choice.unassigned,Option.all,
      Marked.row,note,entry,part,Marked.money,if_false,valid,addressed,
      Bond.direct,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,acc,
      Paid,time,ground,eq_self,true_and,and_assoc]
    exact ⟨fun ⟨_,_,a,b,d,e,_,_,rest⟩ => ⟨a,b,d,e,rest⟩,
      fun ⟨a,b,d,e,rest⟩ => ⟨dif,ea d,a,b,d,e,rfl,b,rest⟩⟩
  · rename_i bad
    simp only [Bool.and_eq_true,beq_iff_eq] at bad
    exact iff_of_false (by intro g; cases g) (fun g => bad ⟨g.1.1,g.1.2.1⟩)

end Dogma.Personal.WorkPromise
