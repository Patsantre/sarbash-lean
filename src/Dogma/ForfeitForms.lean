import Dogma.ForfeitLawTrials
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace Dogma.Forfeit.Law.File
open Writing (Offer Form Reading)
open Obligations.Penalty (Selected)



inductive Proof where
  | established | openForm | notProved | clash
  deriving DecidableEq, Repr

def forms : List Form := [.oral,.signed,.exchange,.notarial]

theorem allForms (x : Form) : x ∈ forms := by cases x <;> decide

def alternatives (a : Offer) : Proof → List (Offer × Evidence)
  | .established => [(a,.yes)]
  | .openForm => forms.map fun f => ({a with form:=f},.yes)
  | .notProved => [(a,.no)]
  | .clash => []

def usable (a : Offer) :=
  Writing.samePaper a && a.debtor.byWhom != a.creditor.byWhom

def versions (a : Option Offer) (p : Proof) : List (Option Offer × Evidence) :=
  match a with
  | none => [(none,.unknown)]
  | some x => ((alternatives x p).filter (fun z => usable z.1)).map fun z => (some z.1,z.2)

theorem choice_iff (a p y q) :
    (some y,q) ∈ versions (some a) p ↔
    (y,q) ∈ alternatives a p ∧ (y.separate=true ∨ y.main=y.form) ∧
      y.debtor.byWhom≠y.creditor.byWhom := by
  simp [versions,usable,Writing.samePaper,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨z,w⟩,⟨m,h,j⟩,rfl,rfl⟩; exact ⟨m,h,j⟩
  rintro ⟨g,h,j⟩;exact ⟨(y,q),⟨g,h,j⟩,rfl,rfl⟩

theorem unknown_iff (a y q) :
    (some y,q) ∈ versions (some a) .openForm ↔
    q=.yes ∧ y={a with form:=y.form} ∧ (a.separate=true ∨ a.main=y.form) ∧
      a.debtor.byWhom≠a.creditor.byWhom := by
  rw [choice_iff]
  simp only [alternatives,List.mem_map,allForms,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,rfl,rfl⟩,r,h⟩; exact ⟨rfl,rfl,r,h⟩
  rintro ⟨rfl,h,k,m⟩
  refine ⟨⟨y.form,h.symm,rfl⟩,?_,?_⟩ <;> rw [h] <;> assumption

structure Terms where
  law : Option Statute
  draft : Option Offer
  proof : Proof
  active : Moment
  untilDay : Option Moment
  coin : Key
  deriving DecidableEq

structure Row where
  document : Option Offer
  confirmed : Evidence
  quote : Ruling
  deriving DecidableEq

def rawResults (v : Reading) (s : Terms) (p : Day) :=
  if p.file.breach.debt.debtor=p.file.breach.debt.creditor then []
  else (versions s.draft s.proof).bind fun a =>
    (decideDay v s.law a.1 p a.2).map fun r => Row.mk a.1 a.2 r

theorem rawResults_iff (v s p r) :
    r ∈ rawResults v s p ↔
    p.file.breach.debt.debtor≠p.file.breach.debt.creditor ∧
    (r.document,r.confirmed) ∈ versions s.draft s.proof ∧
    r.quote ∈ decideDay v s.law r.document p r.confirmed := by
  unfold rawResults
  split
  · next h => simp [h]
  · next h =>
    simp only [h,ne_eq,not_false_eq_true,true_and,Joint.collect,List.mem_map]
    constructor
    · rintro ⟨⟨a,b⟩,x,w,e,rfl⟩; exact ⟨x,e⟩
    rintro ⟨x,e⟩;exact ⟨_,x,_,e,by cases r;rfl⟩

def unique (rows : List Row) :=
  match rows with
  | [] => none
  | x::xs => if xs.all (fun q => decide (q.quote=x.quote)) then some x.quote else none

theorem agreed (xs r) : unique xs=some r ↔ xs≠[] ∧ ∀ x ∈ xs, x.quote=r := by
  cases xs with
  | nil => simp [unique]
  | cons x xs =>
    simp only [unique,List.all_eq_true,decide_eq_true_eq]
    split
    · next h =>
      constructor
      · rintro k; cases k; exact ⟨by simp,fun y p => by rcases List.mem_cons.mp p with rfl|m; rfl;exact h y m⟩
      exact fun k => congrArg some (k.2 _ (.head _))
    · next h =>
      exact iff_of_false (by intro f;cases f)
        (fun v => h (fun y m => (v.2 y (.tail _ m)).trans (v.2 x (.head _)).symm))



def commonFloor (v : Reading) (s : Terms) (p : Day) : Option Ruling := do
  let a ← s.law
  let base := floor a.minimum
  if s.proof=.notProved ∧ base ∈ decideDay v s.law none p .unknown ∧
      unique (rawResults v {s with proof:=.openForm} p)=some base
  then some base else none

theorem certificate (v s p z) :
    commonFloor v s p=some z ↔
    let xs := rawResults v {s with proof:=.openForm} p
    (∃ m, s.law=some m ∧ z=floor m.minimum) ∧ s.proof=.notProved ∧
      z ∈ decideDay v s.law none p .unknown ∧ xs≠[] ∧ (∀ a ∈ xs, a.quote=z) := by
  dsimp only
  rw [←agreed]
  cases h : s.law with
  | none => simp [commonFloor,h]
  | some m =>
    simp only [commonFloor,h,bind,Option.bind,Option.some.injEq]
    split
    · next k =>
      constructor
      · rintro e;cases e;exact ⟨⟨_,rfl,rfl⟩,k⟩
      · rintro ⟨⟨w,rfl,rfl⟩,_⟩;rfl
    · next k =>
      refine iff_of_false (by intro e;cases e) ?_
      rintro ⟨⟨w,rfl,rfl⟩,b⟩
      exact k b

def resolveForm (v : Reading) (s : Terms) (p : Day) (r : Ruling) :=
  match r with
  | .documents | .atLeast _ => (commonFloor v s p).getD r
  | _ => r

def results (v : Reading) (s : Terms) (p : Day) :=
  (rawResults v s p).map (fun w => {w with quote:=resolveForm v s p w.quote})

theorem results_iff (v s p r) :
    r ∈ results v s p ↔
    p.file.breach.debt.debtor≠p.file.breach.debt.creditor ∧
    (r.document,r.confirmed) ∈ versions s.draft s.proof ∧
    r.quote ∈ (decideDay v s.law r.document p r.confirmed).map (resolveForm v s p) := by
  simp only [results,List.mem_map,rawResults_iff]
  constructor
  · rintro ⟨a,⟨h,j,l⟩,rfl⟩; exact ⟨h,j,_,l,rfl⟩
  rintro ⟨k,f,z,m,h⟩
  exact ⟨⟨r.document,r.confirmed,z⟩,⟨k,f,m⟩,by cases r;simp_all⟩

theorem noMix (v s p r) (h : r ∈ results v s p) {a : Offer} (k : r.document=some a) :
    Writing.samePaper a=true ∧ a.debtor.byWhom≠a.creditor.byWhom := by
  have w := ((results_iff ..).mp h).2.1
  rw [k] at w
  cases m : s.draft with
  | none => simp [versions,m] at w
  | some y =>
    rw [m] at w
    obtain ⟨_,j,l⟩ := (choice_iff ..).mp w
    exact ⟨by simpa [Writing.samePaper] using j,l⟩

end Dogma.Forfeit.Law.File
