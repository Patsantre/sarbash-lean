import Dogma.CessionOwn
import Dogma.CessionLastHolder
import Dogma.CreditorInterest
import Dogma.ReceiverDates
set_option autoImplicit false
namespace Dogma.Cession.Defence.Failure
open Mail Redress




structure Act where
  move : Move
  whenDue : Moment
  ends : Moment
  necessary : Bool
  noAlternative : Bool
  ready : Bool

def plea (a : Act) : Plea :=
  ⟨a.move.key,a.move.debtor,a.move.next,a.whenDue,a.whenDue,a.whenDue,true⟩

def supports (v : Start) (s : State) (b : Box) (a : Act) :=
  s.history.getLast?==some a.move && datesIn b a.whenDue s.history &&
    inOffice v s b (plea a) a.move.next a.whenDue &&
    s.current.terms.due.earlier a.whenDue && a.whenDue.earlier a.ends &&
    Foreign.cashBond s.current.b && decide (0<s.current.b.units) &&
    a.necessary && a.noAlternative && a.ready

def Ground (v : Start) (s : State) (b : Box) (a : Act) :=
  s.history.getLast?=some a.move ∧ (∀ m ∈ s.history, ConsistentDates b m a.whenDue) ∧
    inOffice v s b (plea a) a.move.next a.whenDue=true ∧
    s.current.terms.due.earlier a.whenDue=true ∧ a.whenDue.earlier a.ends=true ∧
    s.current.b.conduct=.doAct ∧ (∃ k, s.current.b.object=.money k) ∧
    0<s.current.b.units ∧ a.necessary=true ∧ a.noAlternative=true ∧ a.ready=true

theorem applicable (v s b a) : supports v s b a=true ↔ Ground v s b a := by
  simp [supports,Ground,chainDates,Foreign.cashBond_iff,and_assoc]

def calendar (s : State) (a : Act) : Redress.Delay.Calendar :=
  let d := s.current.b
  ⟨d,s.current.terms.due,[],[⟨d,⟨0,d.units⟩,a.whenDue,a.ends,a.noAlternative,false⟩]⟩

theorem stopped {v s b a} (h : Ground v s b a) (i : Nat) (p : i<s.current.b.units) :
    let c := calendar s a
    Redress.Delay.creditor c i a.whenDue=true ∧
    ForcedUse.sanction c i a.whenDue true=false ∧
    ForcedUse.use .impossible c i a.whenDue=false := by
  obtain ⟨_,_,_,_,f,_,_,q,_,w,_⟩ := h
  have same : a.whenDue.through a.whenDue=true := by simp [Moment.through_iff]
  have k : Redress.Delay.prevents (calendar s a) i a.whenDue=true := by
    simp [Redress.Delay.prevents,calendar,Redress.Delay.affects,Redress.Delay.Part.fits,
      Redress.Delay.Part.covers,Redress.Delay.ongoing,f,w,q,p,same]
  exact ⟨(Redress.Delay.excludes _ _ _ k).2 (by simp [Redress.Delay.openAt,calendar,p]),
    ForcedUse.stopped _ _ _ k _ _⟩




open Redress.Cooperate in
def evidenceFor (s : Moment) (d : Defence) : Defence :=
  d.atEvent s

def issue (v : Start) (r : Right) (b : Box) (xs : List (Item Action))
    (a : Act) (t : Moment) (d : Cooperate.Defence) (l : Loss) :=
  (review r b a.whenDue xs).bind fun s =>
    if supports v s b a then
      Cooperate.recover .all (calendar s a) 0 a.whenDue t (evidenceFor a.whenDue d) l
    else none

theorem damages (v r b xs a t d l z) : issue v r b xs a t d l=some z ↔
    ∃ s, review r b a.whenDue xs=some s ∧ Ground v s b a ∧
      Cooperate.recover .all (calendar s a) 0 a.whenDue t (evidenceFor a.whenDue d) l=some z := by
  simp only [issue,Option.bind_eq_some,←applicable]
  apply exists_congr
  intro s
  cases supports v s b a <;> simp

theorem against {v r b xs a t d l z} (ok : issue v r b xs a t d l=some z) :
    z.creditor=a.move.debtor ∧ z.debtor=a.move.next ∧ z.units=l.units ∧
    z.key≠a.move.key ∧ (v=.acquired ∨ seen b a.whenDue a.move=true) := by
  obtain ⟨s,_,⟨k,_,g,_⟩,e⟩ := (damages ..).mp ok
  obtain ⟨⟨i,p,q,_⟩,_,m,j,_,_,f⟩ := (inOffice_iff ..).mp g
  obtain ⟨w,y,u,ne⟩ := Cooperate.inverted _ _ _ _ _ _ _ _ e
  have eq : m=a.move := Option.some.inj (j.symm.trans k)
  subst m
  exact ⟨w.trans p.symm,y.trans q.symm,u,fun z => ne (z.trans i),
    f.imp_right ((notified ..).mpr)⟩
end Dogma.Cession.Defence.Failure
