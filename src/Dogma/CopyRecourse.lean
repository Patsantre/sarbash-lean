import Dogma.GuaranteeThreeMoves


set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.Inside.Copy

open Obligations.IndependentGuarantee.Presentation (Requirement)

def fits (a : Call.Annexure) (r : Requirement Key) :=
  a.kind==r.kind && r.forms.all (fun fs => decide (a.form ∈ fs))

def lack (x : File) :=
  Call.written x.request && Call.mentions x.request &&
  (rule x).required.any (fun r => !(x.request.main.annexes.any (fun a => fits a r)))

def Absent (x : File) :=
  Call.written x.request=true ∧ Call.mentions x.request=true ∧
    ∃ r ∈ (rule x).required, ∀ a ∈ x.request.main.annexes, a.kind=r.kind →
      ∃ fs,r.forms=some fs ∧ a.form ∉ fs

theorem noneFits (x : File) (r : Requirement Key) :
    (!(x.request.main.annexes.any (fun a => fits a r)))=true ↔
      ∀ a ∈ x.request.main.annexes, a.kind=r.kind →
        ∃ fs,r.forms=some fs ∧ a.form ∉ fs := by
  rw [Bool.not_eq_true',←Bool.not_eq_true,List.any_eq_true]
  cases e : r.forms <;> simp [fits,e,Option.all]

theorem missingShape (x) : lack x=true ↔ Absent x := by
  simp only [lack,Absent,Bool.and_eq_true,List.any_eq_true,noneFits,and_assoc]

theorem includesEmpty (x) (h : missing x=true) : lack x=true := by
  obtain ⟨w,m,e,d⟩ := (missing_iff ..).mp h
  apply (missingShape ..).mpr
  unfold Absent
  cases u : (rule x).required with
  | nil => exact absurd u d
  | cons r rs => exact ⟨w,m,r,by simp,by simp [e]⟩

theorem incompatible (x) (h : lack x=true) : good x=false := by
  obtain ⟨_,_,r,i,no⟩ := (missingShape ..).mp h
  rw [←Bool.not_eq_true,good_iff]
  intro a
  have j : Call.paperwork (text x) (rule x) x.request=true := a.2.1.2.2.1
  simp only [Call.paperwork,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at j
  obtain ⟨d,mem,k⟩ := j.2 r i
  simp only [Call.appears,Bool.and_eq_true,beq_iff_eq] at k
  obtain ⟨fs,t,y⟩ := no d mem k.1.1
  have ok := k.1.2
  simp [t,y] at ok

def resolved (x : File) := settled x && x.grants.all (fun a => a.effective != .conflict)

theorem complete (x) : resolved x=true ↔ x.complete=.yes ∧
    ∀ a ∈ x.grants, a.effective=.yes ∨ a.effective=.no := by
  simp only [resolved,settled_iff,Bool.and_eq_true,List.all_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨⟨u,j⟩,k⟩
    refine ⟨u,fun a m => ?_⟩
    have b := j a m
    have c := k a m
    cases e : a.effective <;> simp_all
  · rintro ⟨u,k⟩
    exact ⟨⟨u,fun a m => by rcases k a m with t|t <;> simp [t]⟩,
      fun a m => by rcases k a m with t|t <;> simp [t]⟩

def report (x : File) (v : Approach) :=
  if actual x && resolved x && (good x || lack x) then
    some (good x,good x || approved v x,coverage x)
  else none

theorem defect (x v b n) : report x v=some (false,b,n) ↔
    actual x=true ∧ resolved x=true ∧ lack x=true ∧ approved v x=b ∧
    part (text x) x.paid .performance x.cut .common x.grants=n := by
  cases w : good x
  · simp [report,coverage,w,and_assoc]
  · have u : lack x=false := by
      cases h : lack x
      · rfl
      · have e := incompatible _ h; rw [w] at e;contradiction
    simp [report,w,u]

theorem ordinary (x v b n) : report x v=some (true,b,n) ↔
    actual x=true ∧ resolved x=true ∧ proper x ∧ b=true ∧
    ((x.issuance.term=.insurance ∧ n=0) ∨ (x.issuance.term≠.insurance ∧ n=x.paid.what.units)) := by
  cases w : good x <;> cases h : x.issuance.term <;> cases b <;>
    simp [report,coverage,credit,h,w,←good_iff,and_assoc,eq_comm (a:=n)]

theorem exception_iff {x v b m} (p : report x v=some (false,b,m)) (n : Nat) (z : 0<n) :
    n≤m ↔ n≤x.paid.what.units ∧
      ∃ a ∈ x.grants, ∃ s, Covers (text x) x.paid .performance x.cut s n a := by
  obtain ⟨_,_,_,_,rfl⟩ := (defect ..).mp p
  rw [part_iff _ _ _ _ _ _ _ z]
  simp only [true_or,true_and]
  constructor
  · rintro ⟨u,⟨a,i,c⟩|⟨a,i,c⟩⟩
    · exact ⟨u,a,i,.agreement,c⟩
    · exact ⟨u,a,i,.approval,c⟩
  · rintro ⟨u,a,i,s,h⟩
    cases s
    · exact ⟨u,.inl ⟨a,i,h⟩⟩
    · exact ⟨u,.inr ⟨a,i,h⟩⟩


end Dogma.Guarantee.Recourse.Inside.Copy
