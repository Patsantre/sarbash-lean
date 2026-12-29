import Dogma.AmountTerms




set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
namespace Dogma.Amount.Basic
open Components

def applyOrdinary (b : Bond) (s : Debt) (t : Moment) (xs : List (Item Delivery))
    (request : Option Sequence) :=
  if b.debtor != b.creditor && b.conduct == Mode.doAct && s.parts.late==0 &&
      decide (0<volume b t xs) && decide (volume b t xs<b.units) then
    credit .fixedLast b none request s t xs
  else none

def Three (s : Debt) (p : Nat) (z : Parts) :=
  ∃ i j k, i≤s.collection ∧ j≤s.use ∧ k≤s.body ∧ i+j+k=p ∧
    (0<j+k → i=s.collection) ∧ (0<k → j=s.use) ∧
    z=⟨s.collection-i,s.use-j,s.body-k,0⟩

theorem three_iff (s : Debt) (p : Nat) (z : Parts) (h : s.parts.late=0)
    (inside : p<s.parts.total) : remains {} s.parts p=z ↔ Three s p z := by
  change rest s.parts (distribute s.parts p)=z ↔ Three s p z
  constructor
  · rintro rfl
    obtain ⟨a,b,c,d,m,q,r,_⟩ := (ranked_iff s.parts p _).mp rfl
    refine ⟨_,_,_,a,b,c,?_,?_,?_,?_⟩
    · simp only [Parts.total] at inside m
      omega
    · intro pos
      exact q (by omega)
    · intro pos
      exact r (by omega)
    · simp [rest,h]
      <;> exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨i,j,k,a,b,c,u,v,w,rfl⟩
    have rank : Ranked s.parts p ⟨i,j,k,0⟩ := by
      refine ⟨a,b,c,Nat.zero_le _,?_,?_,?_,?_⟩
      · simp [Parts.total] at inside ⊢
        omega
      · simpa using v
      · simpa using w
      · simp
    rw [(ranked_iff ..).mpr rank]
    simp [rest,h]
      <;> exact ⟨rfl,rfl,rfl⟩

def Authorized (b : Bond) (s : Debt) (t : Moment) (xs : List (Item Delivery)) (z : Parts) :=
  b.debtor≠b.creditor ∧ b.conduct=.doAct ∧ s.parts.late=0 ∧ Trace.Admissible xs ∧
  s.parts.total=b.units ∧ (∃ c, b.object=.money c) ∧
  ∃ p, Received b t xs p ∧ 0<p ∧ p<b.units ∧ Three s p z

theorem ordinary_iff (b s t xs request z) :
    applyOrdinary b s t xs request=some z ↔ Authorized b s t xs z := by
  have guard (p : Bool) (a : Option Parts) : (if p then a else none)=some z ↔ p=true ∧ a=some z := by
    cases p <;> simp
  rw [applyOrdinary,guard,credit_iff]
  simp only [Authorized,Selected,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
    beq_iff_eq,← received_iff,← apply_iff,and_assoc]
  constructor
  · rintro ⟨d,c,h,low,high,ok,size,money,_,_,k,p,x,rfl,rfl,rfl,final⟩
    exact ⟨d,c,h,ok,size,money,_,rfl,low,high,(three_iff _ _ _ h (by omega)).mp final⟩
  · rintro ⟨d,c,h,ok,size,money,p,rfl,low,high,x⟩
    have a := (three_iff _ _ _ h (by omega)).mpr x
    exact ⟨d,c,h,low,high,ok,size,money,d,c,_,_,_,rfl,rfl,rfl,a⟩

theorem thirds (req) :
    let q := fun xs => applyOrdinary (loan 1000) awarded ⟨1,3⟩ xs req
    q [event 2 2 600]=some ⟨0,0,400,0⟩ ∧
    q [event 2 2 199]=some ⟨1,300,500,0⟩ ∧
    q [event 2 2 200]=some ⟨0,300,500,0⟩ ∧
    q [event 2 2 201]=some ⟨0,299,500,0⟩ ∧
    q [event 2 2 499]=some ⟨0,1,500,0⟩ ∧
    q [event 2 2 500]=some ⟨0,0,500,0⟩ ∧
    q [event 2 2 501]=some ⟨0,0,499,0⟩ ∧
    q [event 2 2 600]=q [event 2 2 101,event 3 3 499] ∧
    q [event 2 2 600,event 2 3 1]=none ∧
    q [event 2 2 999]=some ⟨0,0,1,0⟩ ∧ q [event 2 2 1000]=none ∧ q []=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Amount.Basic
