import Dogma.SeriesAllDays
set_option autoImplicit false
namespace Dogma.Repeat.Common.Series.Dates.Calendar
open Life Life.Ledger Revision Integrated

inductive Issue where
  | input
  | day (reason : Problem)

def why (i : Input) (d : Day) :=
  match daily i d with
  | .error x => Problem.journal d x
  | .ok (.error x) => .series d x
  | .ok (.ok a) => if a.readings.isEmpty then .noReading d else .notHeld d

def checked (i : Input) : List Day → Except Issue (List (List Page))
  | [] => .ok [[]]
  | d::ds =>
    match checked i ds with
    | .error e => .error e
    | .ok ls =>
      let out := join i d ls
      if out.isEmpty then .error (.day (why i d)) else .ok out

theorem checked_iff (i ds ls) : checked i ds=.ok ls ↔ ls=all i ds ∧ ls≠[] := by
  induction ds generalizing ls with
  | nil => simp only [checked,all,Except.ok.injEq]
           exact ⟨by rintro rfl; exact ⟨rfl,by decide⟩,fun e => e.1.symm⟩
  | cons d ds ih =>
    rw [checked,all]
    cases k : checked i ds with
    | error e =>
      have empty : all i ds=[] := by
        by_cases t : all i ds=[]
        · exact t
        · have a := (ih _).mpr ⟨rfl,t⟩
          rw [k] at a;contradiction
      have j : join i d []=[] := by
        unfold join
        induction choices i d with
        | nil => rfl
        | cons _ _ g => exact g
      simp [empty,j]
    | ok xs =>
      obtain ⟨rfl,_⟩ := (ih xs).mp k
      cases x : join i d (all i ds) with
      | nil => simp [x,List.isEmpty]
      | cons =>
        simp only [x,List.isEmpty,Bool.false_eq_true,if_false,Except.ok.injEq]
        exact ⟨by rintro rfl; exact ⟨rfl,by intro e;cases e⟩,fun e => e.1.symm⟩

theorem whole (i ls) (ok : Valid i) (a : ls ∈ all i (dates i)) :
    (∀ d, (∃ v, (d,v) ∈ ls) ↔ i.first≤d ∧ d≤last i) ∧
    (∀ p ∈ ls, ∃ x, daily i p.1=.ok (.ok x) ∧ p.2 ∈ x.readings) ∧
    (∀ p ∈ ls, ∀ q ∈ ls, p.1<q.1 → carries i.file p.2 q.2=true) := by
  obtain ⟨e,k,g⟩ := preserved _ _ _ ((all_iff ..).mp a)
  refine ⟨?_,fun p h => (choices_iff ..).mp (k _ h),g⟩
  intro d
  rw [←dates_iff i d ok,←e,List.mem_map]
  exact ⟨fun ⟨v,h⟩ => ⟨(d,v),h,rfl⟩,fun ⟨p,h,e⟩ => ⟨p.2,by rw [←e];exact h⟩⟩

end Dogma.Repeat.Common.Series.Dates.Calendar

namespace Dogma.Public
open Life Life.Ledger Revision Integrated Repeat.Common.Series Repeat.Common.Series.Dates
def allEvenings (i : Calendar.Input) :=
  if Calendar.allowed i then Calendar.checked i (Calendar.dates i) else .error .input

theorem allEvenings_iff (i ls) :
    allEvenings i=.ok ls ↔ Calendar.Valid i ∧ ls≠[] ∧ ls=Calendar.all i (Calendar.dates i) := by
  unfold allEvenings
  split
  · rename_i h;rw [Calendar.checked_iff];exact
      ⟨fun e => ⟨(Calendar.allowed_iff ..).mp h,e.2,e.1⟩,fun e => ⟨e.2.2,e.2.1⟩⟩
  · rename_i q;exact iff_of_false (by intro x;cases x) (fun x => q ((Calendar.allowed_iff ..).mpr x.1))

theorem noGaps (i ls) (h : allEvenings i=.ok ls) (t) (m : t ∈ ls) :
    (∀ d, (∃ v, (d,v) ∈ t) ↔ i.first≤d ∧ d≤Calendar.last i) ∧
    (∃ a, series i.source strict i.file=.ok (.ok a) ∧ ∃ v ∈ a.readings, (Calendar.last i,v) ∈ t) ∧
    (∀ p ∈ t, ∀ q ∈ t, p.1<q.1 → ∀ a ∈ p.2.course, ∃ b ∈ q.2.course, Extends i.file a b) := by
  obtain ⟨v,_,rfl⟩ := (allEvenings_iff ..).mp h
  obtain ⟨a,b,c⟩ := Calendar.whole _ _ v m
  obtain ⟨u,p⟩ := (a _).mpr ⟨v.1,Nat.le_refl _⟩
  obtain ⟨d,w,f⟩ := b _ p
  change Calendar.daily i (Calendar.last i)=_ at w
  rw [Calendar.endDay _ v] at w
  exact ⟨a,⟨d,w,u,f,p⟩,fun x z y q r => (carries_iff ..).mp (c _ z _ q r)⟩
end Dogma.Public
