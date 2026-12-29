import Dogma.MixedDivision
set_option autoImplicit false
namespace Dogma.Redress.Shared.Division


def verdict (v : Policy) (x : Hearing) (l : Limits) (c : Cut) :=
  (hear v x).filter fun y => applicable y.2 l x.loss.units c

theorem permits (v x l c e q) : (e,q)∈verdict v x l c ↔
    Witness x e ∧ powers v (byRisk x) x.assessment.facts e=q ∧
    DivisionOf q l x.loss.units c := by
  simp [verdict,List.mem_filter,authority,limited,and_assoc]

def oldCase (x : Hearing) (e : Episodes) (c : Cut) (paid : Nat) : Case :=
  ⟨x.file,x.loss,x.assessment.facts,x.assessment.growth,x.assessment.omission,e,c.prior,paid⟩

def order (x : Hearing) (c : Cut) : Decision :=
  ⟨x.loss.units,remainder x.loss.units c,x.hearing⟩

theorem sound (v x l c e q t paid)
    (h : (e,q)∈verdict v x l c) (u : x.hearing.through t=true) :
    judgment v (oldCase x e c paid) t (order x c)=
      some (.decided (account x.loss.units c.prior (remainder x.loss.units c) paid)) := by
  obtain ⟨⟨d,g,j,w⟩,rfl,r⟩ := (permits ..).mp h
  obtain ⟨_,_,_,_,_,_,k,i,f⟩ := d
  have b := (Fault.attach .business .text x.file x.hearing x.loss
    (newDuty x.file.breach x.loss)).mpr ⟨k,i,f,rfl⟩
  have m := i.2.1
  rw [Moment.inside,Bool.and_eq_true] at m
  have o : x.file.breach.event.through x.hearing=true := by
    simp only [Moment.inside,Bool.and_eq_true,Moment.through_iff] at m ⊢
    omega
  have s := scalar _ _ _ _ r
  rw [total] at s
  exact (decision ..).mpr ⟨u,o,m.2,_,b,by simp [oldCase,Episodes.fits,g,j,w],rfl,s,rfl⟩

theorem preserved (v x l c e q paid)
    (h : (e,q)∈verdict v x l c) :
    let b := x.loss.units
    let left := remainder b c
    let z := account b c.prior left paid
    c.prior+z.further=removed c ∧
    b=removed c+min paid left+z.unpaid ∧ paid=min paid left+z.excess := by
  have k := (permits ..).mp h
  obtain ⟨_,_,w,m,_⟩ := reconciliation _ _ _ _ k.2.2
  simp only [account]
  omega



def only (n : Nat) : Cut := ⟨n,0,0,0,0⟩
def alone (v : Policy) (x : Hearing) (l : Limits) (e : Episodes) (q : Powers) :=
  if (e,q) ∈ hear v x then
    ((throughZero x.loss.units).filter fun n => applicable q l x.loss.units (only n)).map
      (fun n => x.loss.units-n)
  else []

theorem standalone (q : Powers) (l b n) (m : q.jointAct=.must) :
    applicable q l b (only n)=true ↔ 0<n ∧ n<b ∧ Fraction l b n := by
  simp [limited,DivisionOf,m,only,removed,covered]
  constructor
  · rintro ⟨h,p,f,_⟩;exact ⟨p,h,f⟩
  rintro ⟨p,h,f⟩;exact ⟨h,p,f,by omega⟩

theorem residual (v x l e) (q : Powers) (u) (m : q.jointAct=.must) :
    u∈alone v x l e q ↔ (e,q)∈hear v x ∧
      ∃ n,0<n ∧ n<x.loss.units ∧ Fraction l x.loss.units n ∧ n+u=x.loss.units := by
  by_cases h : (e,q)∈hear v x
  · simp only [alone,if_true,List.mem_map,List.mem_filter,throughZero_iff,
      standalone _ _ _ _ m,h,true_and]
    constructor
    · rintro ⟨n,⟨_,a,b,d⟩,rfl⟩;exact ⟨n,a,b,d,by omega⟩
    rintro ⟨n,a,b,d,g⟩;exact ⟨n,⟨by omega,a,b,d⟩,by omega⟩
  simp [alone,h]

theorem fixed (v x e) (q : Powers) (s u) (m : q.jointAct=.must) :
    u∈alone v x ⟨some s,none⟩ e q ↔ (e,q)∈hear v x ∧ apportioned s x.loss.units=some u := by
  rw [residual _ _ _ _ _ _ m,share]
  apply and_congr_right;intro _
  apply exists_congr;intro n
  simp [Fraction]
  constructor
  · rintro ⟨a,b,c,d⟩;exact ⟨(c a).1,(c a).2,a,b,d⟩
  rintro ⟨a,b,c,d,f⟩;exact ⟨c,d,fun _ => ⟨a,b⟩,f⟩

theorem unassigned (v x e) (q : Powers) (u) (m : q.jointAct=.must) :
    u∈alone v x openLimits e q ↔ (e,q)∈hear v x ∧ 0<u ∧ u<x.loss.units := by
  rw [residual _ _ _ _ _ _ m]
  simp only [Fraction,openLimits]
  constructor
  · rintro ⟨a,n,g,p,_,w⟩;exact ⟨a,by omega,by omega⟩
  rintro ⟨a,g,p⟩;exact ⟨a,x.loss.units-u,by omega,by omega,by simp,by omega⟩
end Dogma.Redress.Shared.Division
