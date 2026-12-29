import Dogma.CessionClassification
import Dogma.CessionTie


set_option autoImplicit false
namespace Dogma.Cession.Priority.Power
open Exchange (File formal Formed formed_iff proposal proposal_full)
open Warranty (Concern Finding defects)
open Warranty.Classification (notes route)

def ready (x y : File) (t : Moment) :=
  formal x t && formal y t && x.right==y.right && x.contract != y.contract &&
    sameSource x.m y.m

def Full (x y : File) (t : Moment) :=
  Formed x t ∧ Formed y t ∧ x.right=y.right ∧ x.contract≠y.contract ∧
    sameSource x.m y.m=true

theorem ready_iff (x y t) : ready x y t=true ↔ Full x y t := by
  simp [ready,Full,formed_iff,and_assoc]

theorem reverse (x y t) : Full x y t → Full y x t := by
  rintro ⟨a,b,c,d,p⟩
  obtain ⟨i,j,k,l,g,n,u,v,e,r,s⟩ := (common ..).mp p
  refine ⟨b,a,c.symm,Ne.symm d,(common ..).mpr ⟨Ne.symm i,j.symm,k.symm,l.symm,g.symm,Ne.symm n,
    v,u,?_,s,?_⟩⟩
  · rwa [←l,←g]
  · exact r

def choose (x y : File) (t : Moment) : Option (File × File) :=
  if !ready x y t then none
  else if x.m.date.earlier y.m.date then some (x,y)
  else if y.m.date.earlier x.m.date then some (y,x)
  else none

theorem picks (x y t p) : choose x y t=some p ↔
    Full x y t ∧ ((x.m.date.earlier y.m.date=true ∧ p=(x,y)) ∨
                   (y.m.date.earlier x.m.date=true ∧ p=(y,x))) := by
  rw [← ready_iff]
  have early (q : x.m.date.earlier y.m.date=true) : y.m.date.earlier x.m.date=false := by
    rw [← Bool.not_eq_true]
    simp only [Moment.before_iff] at *
    omega
  cases h : ready x y t
  · simp [choose,h]
  cases a : x.m.date.earlier y.m.date
  · cases b : y.m.date.earlier x.m.date <;> simp [choose,h,a,b,eq_comm]
  · simp [choose,h,a,early a,eq_comm]

theorem symmetric (x y t) : choose x y t=choose y x t := by
  have same (p) : choose x y t=some p ↔ choose y x t=some p := by
    rw [picks,picks,or_comm]
    exact and_congr ⟨reverse _ _ _,reverse _ _ _⟩ Iff.rfl
  cases a : choose x y t with
  | some p => exact ((same p).mp a).symm
  | none =>
    cases b : choose y x t with
    | none => rfl
    | some p => have v := (same p).mpr b; rw [a] at v; contradiction

theorem reason {x y t a b} (h : choose x y t=some (a,b)) :
    Full a b t ∧ a.m.date.earlier b.m.date=true ∧
      a.m∈first [a.m,b.m] ∧ a.m.next≠b.m.next := by
  obtain ⟨r,k⟩ := (picks ..).mp h
  have v : Full a b t ∧ a.m.date.earlier b.m.date=true := by
    rcases k with ⟨g,w⟩ | ⟨g,w⟩ <;> cases w
    · exact ⟨r,g⟩
    · exact ⟨reverse _ _ _ r,g⟩
  have i : a.m≠b.m := fun e => ((common ..).mp v.1.2.2.2.2).1 (congrArg Move.id e)
  exact ⟨v.1,v.2,(former _ _ i).mp (by exact (Bool.and_eq_true ..).symm ▸ And.intro v.1.2.2.2.2 v.2)⟩

theorem cannotGiveTwice {x y t a b} (h : choose x y t=some (a,b)) :
    ∃ s, change a.right (proposal a) t true=some s ∧
      s.acquired.b.creditor=a.m.next ∧ s.acquired.b.units=a.right.b.units ∧
      ¬Matches s.acquired b.m ∧ s.prior.b.units=0 := by
  obtain ⟨⟨p,_,_,_,c⟩,_,_,_⟩ := reason h
  have old := ((common ..).mp c).2.2.2.1
  have diff := ((common ..).mp c).2.2.2.2.2.2.1
  refine ⟨_,proposal_full _ _ p,rfl,rfl,?_,by simp [splitAt]⟩
  intro j
  have q : a.m.next=b.m.old := j.2.2.2.1
  exact diff (old.trans q.symm)

def issue (b : File) (c : Concern) : Finding :=
  ⟨b.m.deal,b.m.key,b.m.old,b.m.date.day,b.m.date.day,c,true,true,b.m⟩

def claims (a b : File) (t : Moment) :=
  notes b.m [issue b (.prior a.m),issue b .authority] t.day t.day [] true .broad .context

theorem twoReasons {x y t a b} (h : choose x y t=some (a,b)) :
    claims a b t = [route b.m .broad .context (.prior a.m),route b.m .broad .context .authority] := by
  obtain ⟨⟨_,d,_,_,e⟩,q,_,_⟩ := reason h
  have g := d.1
  have le : b.m.date.day≤t.day := by rw [Moment.through_iff] at g; omega
  have v : a.m.date.day≤b.m.date.day := by rw [Moment.before_iff] at q; omega
  unfold sameSource at e
  simp [claims,notes,defects,issue,Warranty.reaches,Warranty.inTime,Warranty.matched,
        Warranty.shift,le,v,e,q]
end Dogma.Cession.Priority.Power
