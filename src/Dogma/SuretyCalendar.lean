import Dogma.SuretyDays



set_option autoImplicit false
namespace Dogma.Personal.Period.Year
open Obligations Obligations.Surety.Deadline

inductive Start where | due | laterSigning
  deriving DecidableEq, Repr
inductive Action where
  | suit | letter | recognition | restore | suspension | renewal
  deriving DecidableEq, Repr

structure Case where
  security : Key
  main : Key
  holder : Person
  surety : Person
  signed : Date
  due : Date
  acceleration : Option Nat

structure Act where
  security : Key
  main : Key
  by_ : Person
  against : Person
  onDay : Nat
  kind : Action
  deriving DecidableEq, Repr

def last (c : PerformanceTerm.Calendar) (v : Start) (a : Case) :=
  match v with
  | .due => c.lastDay (a.due.afterYears 1)
  | .laterSigning => (Obligations.Surety.Deadline.window c a.signed (.dated a.due) .absent).last

theorem start (c v a) : last c v a =
    c.lastDay ((if v=.laterSigning ∧ a.due.serial<a.signed.serial then a.signed else a.due).afterYears 1) := by
  cases v <;> simp [last,Obligations.Surety.Deadline.window] <;> split <;> rfl

theorem ordinary (c a) (h : a.signed.serial≤a.due.serial) :
    last c .laterSigning a=last c .due a := by
  simp [start,Nat.not_lt_of_ge h]

theorem stable (c v a x) : last c v {a with acceleration:=x}=last c v a := by
  simp only [start]

def firstDay (early : Bool) (a : Case) :=
  max a.signed.serial (if early then min a.due.serial (a.acceleration.getD a.due.serial)
    else a.due.serial)

def party (a : Case) (x : Act) :=
  x.security==a.security && x.main==a.main && x.by_==a.holder && x.against==a.surety

def counts (c : PerformanceTerm.Calendar) (v : Start) (early : Bool) (a : Case) (t : Nat) (x : Act) :=
  party a x && x.kind==.suit && decide (firstDay early a ≤ x.onDay) &&
    decide (x.onDay ≤ last c v a) && decide (x.onDay≤t)

def Filed (c : PerformanceTerm.Calendar) (v : Start) (early : Bool) (a : Case) (t : Nat) (x : Act) :=
  x.security=a.security ∧ x.main=a.main ∧ x.by_=a.holder ∧ x.against=a.surety ∧
  x.kind=.suit ∧ firstDay early a ≤ x.onDay ∧ x.onDay ≤ last c v a ∧ x.onDay ≤ t

theorem counts_iff (c v early a t x) : counts c v early a t x=true ↔ Filed c v early a t x := by
  simp [counts,party,Filed,and_assoc]

def effective (c v early) (a : Case) (xs : List Act) (t : Nat) :=
  decide (a.signed.serial ≤ t) &&
    (decide (t < last c v a) || xs.any (counts c v early a t))

theorem survives (c v early a xs t) : effective c v early a xs t=true ↔
    a.signed.serial ≤ t ∧ (t<last c v a ∨ ∃ x ∈ xs, Filed c v early a t x) := by
  simp [effective,List.any_eq_true,counts_iff]

theorem ignores (c v early a xs ys t) (u : ∀ x ∈ ys, x.kind≠Action.suit) :
    effective c v early a (xs++ys) t=effective c v early a xs t := by
  apply Bool.eq_iff_iff.mpr
  rw [survives,survives]
  constructor
  · rintro ⟨p,h|⟨x,k,w⟩⟩
    · exact ⟨p,.inl h⟩
    · rcases Joint.append.mp k with j|j
      · exact ⟨p,.inr ⟨x,j,w⟩⟩
      · exact False.elim ((u _ j) w.2.2.2.2.1)
  · rintro ⟨p,h|⟨x,k,w⟩⟩
    · exact ⟨p,.inl h⟩
    · exact ⟨p,.inr ⟨x,Joint.append.mpr (.inl k),w⟩⟩

theorem closed (c v early a xs t) (p : a.signed.serial ≤ t) (q : last c v a≤t)
    (k : effective c v early a xs t=false) (ys u) (h : t≤u)
    (later : ∀ y ∈ ys, t<Act.onDay y) : effective c v early a (xs++ys) u=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨_,d|⟨x,j,m,n,o,r,f,g,b,_⟩⟩ := (survives ..).mp hit
  · omega
  rcases Joint.append.mp j with j|j
  · have old := (survives c v early a xs t).mpr
      ⟨p,.inr ⟨x,j,m,n,o,r,f,g,b,by omega⟩⟩
    exact Bool.false_ne_true (k.symm.trans old)
  · have late := later _ j;omega



def comparable (f : Facts) (a : Case) (x : Act) (k : Filing) :=
  party a x=true ∧ k.key=f.key ∧ k.plaintiff=f.creditor ∧ k.defendant=f.guarantor ∧
  (k.mode=.lawsuit ↔ x.kind=.suit)

theorem bridge (c s early) (a : Case) (xs : List Act) (t v) (f : Facts) (ks : List Filing) (m) (d : f.duration=none)
    (j : a.signed.serial≤t ↔ f.signed≤m)
    (end_ : t<last c s a ↔ m<(Period.window v f).2)
    (represents : Act → Filing → Prop)
    (linked : ∀ x k, x ∈ xs → k ∈ ks → represents x k → comparable f a x k →
      ((begins v f ≤ k.submitted ∧ k.submitted ≤ (Period.window v f).2) ↔
        firstDay early a ≤ x.onDay ∧ x.onDay ≤ last c s a ∧ x.onDay≤t))
    (day : ∀ x ∈ xs, party a x=true → ∃ k ∈ ks, represents x k ∧ comparable f a x k)
    (month : ∀ k ∈ ks, k.key=f.key → k.plaintiff=f.creditor → k.defendant=f.guarantor →
      ∃ x ∈ xs, represents x k ∧ comparable f a x k) :
    effective c s early a xs t=live v f ks m := by
  apply Bool.eq_iff_iff.mpr
  rw [survives,still_iff,j,end_]
  have z : ∀ n, f.duration=some n → m<f.signed+n := by simp [d]
  have hz : (v.pendingFixed=true ∨ ∀ n, f.duration=some n → m<f.signed+n) := .inr z
  rw [and_iff_right hz]
  apply and_congr_right;intro _
  apply or_congr_right
  constructor
  · rintro ⟨x,g,k1,k2,k3,k4,o,w⟩
    obtain ⟨k,e,r,b⟩ := day x g (by simp [party,k1,k2,k3,k4])
    exact ⟨k,e,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.mpr o,(linked x k g e r b).mpr w⟩
  · rintro ⟨k,e,k1,k2,k3,b,h⟩
    obtain ⟨x,g,r,q⟩ := month k e k1 k2 k3
    have p := q.1
    simp only [party,Bool.and_eq_true,beq_iff_eq,and_assoc] at p
    exact ⟨x,g,p.1,p.2.1,p.2.2.1,p.2.2.2,q.2.2.2.2.mp b,(linked x k g e r q).mp h⟩
end Dogma.Personal.Period.Year
