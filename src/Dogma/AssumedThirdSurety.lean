import Dogma.AssumedShield



set_option autoImplicit false
namespace Dogma.Assumption.Protection.Backup
open Obligations.DebtAssumption
open Cession.Archive (clock)
open Personal.NewParty
open Life.Surety
structure Papers where
  ref : Ref Key Person
  course : Exact.Course
  early : List Exact.Before
  later : List Exact.Answer
  complete : Evidence

abbrev Payment := ThirdSuretyPayment Key Person

def fromThis (b : Security) (e : Payment) :=
  e.receipt.under==some b.id && decide (0<e.receipt.amount)

theorem sameReceipt (b e) : fromThis b e=true ↔
    e.receipt.under=some b.id ∧ 0<e.receipt.amount := by
  simp [fromThis,and_assoc]




def simple (x : File) :=
  match current x with
  | .ok (s,_) => !s.thirdSuretyPayments.any (fromThis x.security) &&
      !(s.carriedWithoutCapacity.contains x.security.provider)
  | _ => false

def matchesNotice (x : File) (p : Papers) (q : Point) :=
  let n := p.course.notice
  let b := x.security
  b.instrument.method==.surety && p.ref==b.ref && b.permissions.isEmpty &&
    b.suretyNotice.isNone && p.complete==.yes &&
    clock p.course.transfer==q.changed && n.person==b.provider && n.security==b.id &&
    n.transfer==b.ref.agreement && n.incoming==b.ref.incoming

def Here (x : File) (p : Papers) (q : Point) :=
  let n := p.course.notice
  let b := x.security
  b.instrument.method=.surety ∧ p.ref=b.ref ∧ b.permissions=[] ∧
    b.suretyNotice=none ∧ p.complete=.yes ∧
    clock p.course.transfer=q.changed ∧ n.person=b.provider ∧ n.security=b.id ∧
    n.transfer=b.ref.agreement ∧ n.incoming=b.ref.incoming

theorem located (x p q) : matchesNotice x p q=true ↔ Here x p q := by
  cases h : x.security.permissions <;> cases j : x.security.suretyNotice <;>
    simp [matchesNotice,Here,h,j,List.isEmpty,and_assoc]

def value : Status → Option Bool
  | .gone => some false
  | .waiting => none
  | .stays => some true

def reply (m v) (x : File) (p : Papers) :=
  Exact.decision m v p.course x.atTime p.early p.later

def title (m : Membership) (v : Clock) (u : OldReading) (x : File) (p : Papers) : Option Answer := do
  let q ← point x
  guard (matchesNotice x p q)
  let a ← reply m v x p
  return result u q (value a)

theorem title_iff (m v u x p a) :
    title m v u x p=some a ↔
    ∃ q j,Valid x q ∧ Here x p q ∧ reply m v x p=some j ∧ result u q (value j)=a := by
  simp only [←extract,←located]
  cases g : point x <;> cases b : reply m v x p <;> simp [title,guard,g,b,and_assoc]

def surety (m v u x p) := if simple x then title m v u x p else none

theorem respond (m v u x p a) :
    surety m v u x p=some a ↔
    ∃ q j,Valid x q ∧ Here x p q ∧ simple x=true ∧ reply m v x p=some j ∧ result u q (value j)=a := by
  cases h : simple x <;> simp [surety,h,title_iff]

def Allows (m v) (x : File) (p : Papers) :=
  Exact.Approval m v p.course x.atTime p.early p.later

theorem permission (m v u x p) :
    (∃ a,surety m v u x p=some a ∧ a.incoming=some true) ↔
    (∃ q,Valid x q ∧ Here x p q ∧ simple x=true) ∧ Exact.Ordered p.course x.atTime ∧ Allows m v x p := by
  have e : reply m v x p=some .stays ↔ Exact.Ordered p.course x.atTime ∧ Allows m v x p := by
    simp [reply,Exact.result,Allows]
  rw [←e]
  constructor
  · rintro ⟨a,h,g⟩
    obtain ⟨q,j,k,b,c,d,rfl⟩ := (respond ..).mp h
    cases j <;> simp [result,value] at g
    exact ⟨⟨q,k,b,c⟩,d⟩
  rintro ⟨⟨q,k,b,c⟩,e⟩
  exact ⟨_,(respond ..).mpr ⟨q,_,k,b,c,e,rfl⟩,rfl⟩

theorem waited (m v u x p q)
    (ok : point x=some q) (c : simple x=true) (h : Here x p q) (time : Exact.Ordered p.course x.atTime)
    (no : ¬Allows m v x p) (past : last v p.course.notice < x.atTime.day) :
    surety m v u x p=some (result u q (some false)) := by
  apply (respond ..).mpr
  exact ⟨q,.gone,(extract ..).mp ok,h,c,(Exact.result ..).mpr ⟨time,.inr ⟨no,.inl ⟨past,rfl⟩⟩⟩,rfl⟩

theorem refusalGap (m v x p q)
    (ok : point x=some q) (c : simple x=true) (h : Here x p q) (time : Exact.Ordered p.course x.atTime)
    (no : ¬Allows m v x p) (past : last v p.course.notice < x.atTime.day) :
    surety m v .byPerson x p≠surety m v .whole x p ↔ q.old=true := by
  rw [waited _ _ _ _ _ _ ok c h time no past,waited _ _ _ _ _ _ ok c h time no past]
  simp only [ne_eq,Option.some.injEq]
  simpa using different q (some false)
end Dogma.Assumption.Protection.Backup
