import Dogma.RiskOrigin


set_option autoImplicit false
namespace Dogma.Indemnify

theorem decisive (r n x) :
    (∀ m : Nat, measure r (n+m)=some x) ↔
      measure r n=some x ∧ measure r (n+1)=some x := by
  constructor
  · exact fun h => ⟨h 0,h 1⟩
  rintro ⟨h,k⟩ m
  cases r with
  | fraction f cap =>
    cases cap <;> simp [bargain,and_assoc,Nat.add_mul] at h k ⊢
    all_goals
      by_cases e : f=0
      · subst f; simpa using h
      · generalize m*f=z
        omega
  | fixed f =>
    simp [measure] at h k ⊢
    by_cases g : 0<n+m
    · rw [if_pos g]; exact k
    · have p : m=0 := by omega
      subst m
      exact h
  | _ => simp [bargain] at h

theorem settled_iff (r n b x) :
    settled r n b=some x ↔ ∀ m : Nat, (b=true → m=0) → measure r (n+m)=some x := by
  cases b
  · simp [settled,bind,Option.bind_eq_some,Defects.if_result,decisive,and_comm]
    exact ⟨fun ⟨_,p,rfl,q⟩ => ⟨p,q⟩,fun ⟨p,q⟩ => ⟨x,p,rfl,q⟩⟩
  · simp [settled,bind,Option.bind_eq_some]

theorem robust (w a i xs fixed x) :
    amount w a i xs fixed=some x ↔
      let ys := relevant w a i xs
      roles a=true ∧ Many.Distinct (xs.map Loss.id) ∧ consistent w i ys=true ∧
      ∀ m : Nat, (ready w ys=true → m=0) →
        measure a.rate (total (method a fixed) (documented w ys)+m)=some x := by
  simp only [estimate,settled_iff]

theorem selection (w xs x) :
    x∈documented w xs ↔ x∈xs ∧ x.known.through w.seen=true := by
  simp [documented,List.mem_filter]

theorem noChange (w a i xs fixed x)
    (identity : roles a=true) (pass : Many.Distinct (xs.map Loss.id)) (all : verified w i (relevant w a i xs)=true) :
    amount w a i xs fixed=some x ↔
      measure a.rate (total (method a fixed) (relevant w a i xs))=some x := by
  obtain ⟨cut,_,ids,H⟩ := (strength ..).mp all
  have k : consistent w i (relevant w a i xs)=true := by
    simp only [consistent,Bool.and_eq_true,Many.distinct_iff,List.all_eq_true,credible,and_assoc]
    exact ⟨cut,ids,fun y m => ⟨(H y m).1,(H y m).2.1,(H y m).2.2.1⟩⟩
  have l : ∀ y∈relevant w a i xs, y.known.through w.seen=true :=
    fun y m => (H y m).2.2.2
  have r : ready w (relevant w a i xs)=true := List.all_eq_true.mpr l
  have d : documented w (relevant w a i xs)=relevant w a i xs :=
    by
      have aux (ys : List Loss) (p : ∀ y∈ys, y.known.through w.seen=true) :
          documented w ys=ys := by
        induction ys with
        | nil => rfl
        | cons y zs ih =>
          obtain ⟨q,e⟩ := List.forall_mem_cons.mp p
          change List.filter _ (y::zs)=_
          rw [List.filter_cons,q]
          simp [documented] at ih
          simpa using ih e
      exact aux _ l
  simp [robust,identity,pass,k,r,d]

namespace Trials
def oneCap (n cap extra : Nat) (r : Rate := .fraction 10000 (some cap)) (seen := 30) :=
  let a := {court with rate:=r}
  claim {window with seen:=day seen} a (event a)
    [loss a 71 n,{loss a 72 extra with known:=day 31}]

theorem late :
    oneCap 80 80 1=some 80 ∧ oneCap 80 80 999999=some 80 ∧
    oneCap 79 80 1=none ∧ oneCap 79 80 1 (seen:=31)=some 80 ∧
    oneCap 79 80 1 (.fixed 60)=some 60 ∧ oneCap 0 80 1 (.fixed 60)=none ∧
    oneCap 0 80 1 (.fixed 0)=some 0 ∧ oneCap 79 80 1 (.fraction 10000 none)=none ∧
    oneCap 100 80 1 (.fraction 8000 (some 80))=some 80 ∧
    oneCap 99 80 1 (.fraction 8000 (some 80))=none ∧
    oneCap 80 80 1 (.ceilingOnly 80)=none ∧
    oneCap 80 80 1 .missing=none ∧ oneCap 80 80 1 (seen:=11)=none ∧
    cases 0 80 80 2=some [[1,80]] ∧ cases 0 79 80 2=some [[2,79],[2,80]] := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Indemnify
