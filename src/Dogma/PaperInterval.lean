import Dogma.PaperScope
import Dogma.CreditorInterest




set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Portion.Period
open Delay

def next (u : Moment) : Moment := ⟨u.day,u.pos+1⟩

theorem right (s t : Moment) : (next s).through t=true ↔ s.earlier t=true := by
  rw [Moment.through_iff,Moment.before_iff]
  simp only [next]; omega

theorem left (s t : Moment) : (next s).through (next t)=true ↔ s.through t=true := by
  simp only [Moment.through_iff,next]; omega

def start (a : Tender) (q : Request) :=
  (q.denial.map (fun d => d.address.whenAt)).getD a.cut

def original (a : Tender) (q : Request) := {a with cut:=start a q}

def past (a : Tender) (q : Request) (m : Receipt.Mode) (v : Receipt.Cause) :=
  spanTo (original a q) q m v (next a.cut)

def Stops (a : Tender) (q : Request) (u : Moment) :=
  (start a q).through u=true ∧ u.through a.cut=true ∧
    (∀ x, a.cured=some x → u.earlier x=true) ∧
    (∀ r, q.reply=some r → corrected (checked (original a q) q) r=true →
      u.earlier r.address.whenAt=true)

theorem whenActive (a q m v z) (k : past a q m v=some z) (u : Moment) :
    ongoing z u=true ↔ Stops a q u := by
  obtain ⟨_,_,_,_,rfl⟩ := (bounded ..).mp k
  rw [ongoing,Bool.and_eq_true,←right,maximal,left,persists_iff]
  simp only [Stops,right,checked,documents,original,and_assoc]

theorem whereActive (a q m v z) (k : past a q m v=some z) (n : Nat) (u : Moment) :
    affects a.debt n z=true ∧ ongoing z u=true ↔
      (paidFirst a ≤ n ∧ n < paidFirst a + a.offer.act.what.units) ∧ Stops a q u :=
  and_congr (located _ _ _ _ _ _ k n) (whenActive _ _ _ _ _ k u)

def book (a : Tender) (z : Span) (due : Moment) : Calendar :=
  ⟨a.debt,due,[(⟨0,paidFirst a⟩,a.offer.act.time)],[z]⟩

theorem exactRange (a q m v z) (k : past a q m v=some z)
    (n : Nat) (u due : Moment) :
    creditor (book a z due) n u=true ↔
      (paidFirst a ≤ n ∧ n < paidFirst a + a.offer.act.what.units) ∧ Stops a q u := by
  rw [←whereActive _ _ _ _ _ k,creditor,Bool.and_eq_true]
  rw [show (book a z due).barriers=[z] from rfl]
  simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.and_eq_true]
  constructor
  · exact fun h => h.2
  intro h
  refine ⟨?_,h⟩
  have lo := ((whereActive _ _ _ _ _ k n u).mp h).1.1
  have bound : (rangeOf a).fits a.debt.units=true := by
    have g := (offered _ _ _ _ _ _ k).1
    exact (bounds _ ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp
      ((Bool.and_eq_true ..).mp g).1).1).1).1
  have hi := ((whereActive _ _ _ _ _ k n u).mp h).1.2
  simp only [rangeOf,Part.fits,decide_eq_true_eq] at bound
  have e : n<a.debt.units := by omega
  have j : ¬n<paidFirst a := by omega
  simp [openAt,book,e,Part.covers,j]

theorem protection (a q m v z) (k : past a q m v=some z) (n u due)
    (ready : a.ready=true) (applied : creditor (book a z due) n u=true) :
    hold (original a q) q.ask q.paper q.available q.denial q.reply m=some a.offer.act.what.units ∧
    lateDebt (book a z due) n u=false ∧
    ∀ ground, ForcedUse.sanction (book a z due) n u ground=false := by
  have c := ((exactRange _ _ _ _ _ k n u due).mp applied).1
  have b := ((whereActive _ _ _ _ _ k n u).mpr ((exactRange _ _ _ _ _ k n u due).mp applied)).2
  have l := (protectedPart _ _ _ _ _ _ k ready (book a z due) n u rfl (.head _) b c).1
  exact ⟨(held _ _ _ _ _ _ k ready).2,l,fun g => by simp [ForcedUse.sanction,l]⟩

end Dogma.Redress.Cooperate.Portion.Period
