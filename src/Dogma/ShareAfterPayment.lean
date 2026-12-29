import Dogma.Cosurety
set_option autoImplicit false
namespace Dogma.Personal.Team.Applied



structure Four where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, DecidableEq

def total (x : Four) := x.a+x.b+x.c+x.d

def Fits (x : Four) (n : Nat) (p : Four) :=
  total p=n ∧ p.a≤x.a ∧ p.b≤x.b ∧ p.c≤x.c ∧ p.d≤x.d

instance (x n p) : Decidable (Fits x n p) := by unfold Fits; infer_instance

def left (x p : Four) (i : Fin 4) :=
  if i=0 then x.a-p.a else if i=1 then x.b-p.b else if i=2 then x.c-p.c else x.d-p.d

def quotaLeft (x : Four) (n : Nat) (p : Four) :=
  if Fits x n p then some (exposure .different [2] (left x p)) else none

theorem share (x n p r) : quotaLeft x n p=some r ↔ Fits x n p ∧ r+p.c=x.c := by
  have h : exposure .different [2] (left x p)=x.c-p.c := by
    change 0 + 0 + (x.c-p.c) + 0 = x.c-p.c
    omega
  simp [quotaLeft,h,Fits]
  omega

theorem conservation (x n p r) (h : quotaLeft x n p=some r) :
    exposure .different parties (left x p)+n=total x ∧ r≤total x-n := by
  rw [share] at h
  unfold Fits total at h
  change (x.a-p.a)+(x.b-p.b)+(x.c-p.c)+(x.d-p.d)+n=total x ∧ _
  unfold total
  omega


def possible (x : Four) (n : Nat) :=
  (throughZero x.c).filter (fun r => decide (x.c≤n+r ∧ n+r≤total x))

theorem allDistributions (x n r) :
    r ∈ possible x n ↔ ∃ p, quotaLeft x n p=some r := by
  simp only [possible,List.mem_filter,throughZero_iff,decide_eq_true_eq,share,Fits,total]
  constructor
  · intro h
    let other := n+r-x.c
    refine ⟨⟨min x.a other,min x.b (other-x.a),x.c-r,other-x.a-x.b⟩,?_⟩
    dsimp only [other]
    omega
  rintro ⟨p,h⟩
  omega



theorem cap (x : Four) (n k : Nat) :
    Routes.run ⟨total x,x.c⟩ [.receiptD n,.claimP k]=some ⟨total x-n,x.c⟩ ↔
    0<n ∧ n≤total x ∧ 0<k ∧ k≤min (total x-n) x.c := by
  simp [Routes.run,Routes.post,Option.bind_eq_some,and_assoc]

theorem sameLimit (x n p r) (h : quotaLeft x n p=some r) :
    min (total x-n) x.c=r ↔ p.c=0 ∨ p.a+p.b+p.d=x.a+x.b+x.d := by
  rw [share] at h
  unfold Fits total at h
  unfold total
  omega

def debt : Four := ⟨25,25,25,25⟩

theorem cases25 :
    quotaLeft debt 25 ⟨0,0,25,0⟩ = some 0 ∧
    quotaLeft debt 25 ⟨25,0,0,0⟩ = some 25 ∧
    quotaLeft debt 25 ⟨15,0,10,0⟩ = some 15 ∧
    quotaLeft debt 25 ⟨25,0,25,0⟩ = none ∧
    quotaLeft debt 26 ⟨26,0,0,0⟩ = none ∧
    Routes.run ⟨100,25⟩ [.receiptD 25,.claimP 25] = some ⟨75,25⟩ := by decide

theorem range25 (r : Nat) : r ∈ possible debt 25 ↔ r≤25 := by
  simp [possible,List.mem_filter,throughZero_iff,debt,total]
  omega
end Dogma.Personal.Team.Applied
