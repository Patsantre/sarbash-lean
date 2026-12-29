import Dogma.OffsetBothDates
set_option autoImplicit false
namespace Dogma.Plural.Against.Timeline
open Passive

def internalPayment (q : Inquiry) (e : Step) :=
  let f := q.a.loan.file
  e.deal=f.deal ∧ e.what.which=f.key ∧
    ∃ p∈f.group.payers.ids,∃ k∈f.group.payers.ids,p≠k ∧
      ∃ o n,0<n ∧ e.what.act=.paid p k o n

theorem included (q e) : related q e=true ↔
    e.time.through q.t=true ∧
     ((∃ p n,Posted q.a.loan e p n) ∨ internalPayment q e ∨ 0<forWork q.a q.t e) := by
  have t : (event q.a.loan e).isSome=true ↔ ∃ p n,Posted q.a.loan e p n := by
    simp only [←event_iff]
    cases event q.a.loan e with
    | none => simp
    | some r => obtain ⟨p,n⟩ := r;exact ⟨fun _ => ⟨p,n,rfl⟩,fun _ => rfl⟩
  simp only [related,Bool.and_eq_true,Bool.or_eq_true,t,decide_eq_true_eq,or_assoc]
  cases h : e.what.act <;>
    simp [internalPayment,internal,h,Parties.member_iff,File.side,and_assoc,or_assoc]
  intro _
  apply or_congr Iff.rfl
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨i,j,p,k,n,v⟩
    exact ⟨i,j,_,p,_,k,n,_,_,v,rfl,rfl,rfl,rfl⟩
  rintro ⟨i,j,_,p,_,k,n,_,_,v,rfl,rfl,rfl,rfl⟩
  exact ⟨i,j,p,k,n,v⟩

theorem outside (q e) (h : related q e=false) : forWork q.a q.t e=0 := by
  apply Classical.byContradiction
  intro k
  have i := Nat.pos_of_ne_zero k
  have d := ((forWork_iff _ _ _ _ i).mp rfl).1
  have y := (included ..).mpr ⟨d,Or.inr (Or.inr i)⟩
  rw [h] at y
  contradiction

theorem fees (q : Inquiry) (f : Step → Bool) (es : List Step) :
    feePaid q.a q.t (es.filter f)=feePaid q.a q.t ((es.filter (related q)).filter f) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases k : related q e <;> cases j : f e <;> simp [List.filter,k,j,feePaid,ih]
    rw [outside q e k,Nat.zero_add]

theorem unchanged (q : Inquiry) (es : List Step) (same : es.filter (related q)=rows q) :
    run {q with es:=es}=run q := by
  have r : rows {q with es:=es}=rows q := same
  have f : feePaid q.a q.t es=feePaid q.a q.t q.es := by
    have p := fees q (fun _ => true) es
    have m := fees q (fun _ => true) q.es
    have all (l : List Step) : l.filter (fun _ => true)=l := by
      induction l with
      | nil => rfl
      | cons e l ih => simp [List.filter,ih]
    simp only [all] at p m
    exact p.trans ((congrArg (feePaid q.a q.t) same).trans m.symm)
  have g : feePaid q.a q.t (es.filter (earlier q.a))=feePaid q.a q.t (q.es.filter (earlier q.a)) := by
    rw [fees q _ es,same]
    exact (fees q _ q.es).symm
  have gateEq : clean {q with es:=es}=clean q := by
    unfold clean
    rw [r]
    rfl
  have count : counter {q with es:=es}=counter q := by
    simp only [counter,net,g]
  simp only [run,gateEq,answer,applied,paired,named,count,prior,pre,later,shown,r,f]
end Dogma.Plural.Against.Timeline
