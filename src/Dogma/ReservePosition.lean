import Dogma.RepairLink
import Dogma.ReserveInterest
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Reserve.Position
open Obligations.SecurityPayment (DebtAccount)

def owed (d : Claim) (z : Nat) : DebtAccount Key Person :=
  {debt:=d,fromFund:=z}

theorem archived (d z) :
    (owed d z).remaining=d.amount-z ∧
    (owed d z).outstanding=d.amount+laterPart d-z := by
  have same (x : Claim) : (owed x z).remaining=x.amount-z := by
    change x.amount-(0+z+0-0)=_
    simp
  refine ⟨same _,?_⟩
  cases d with
  | mk i a b v n l =>
    cases l <;> simp only [DebtAccount.outstanding,owed,laterPart,Nat.add_zero] <;>
      first | exact same _ | (change _ - (0+z+0-0)=_;simp)

theorem closed_iff (x t u z) (le : z≤x.due.amount) :
    close x t u z=true ↔ (∃ a, u=some a ∧ a.through t=true) ∨
      x.pact.untilDay.earlier t=true ∧ occurs x.pact x.funding x.trigger t=false ∨
      0<z ∧ (owed x.due z).outstanding=0 := by
  rw [close_iff,(archived ..).2]
  have h : (0<z ∧ z=x.due.amount ∧ laterPart x.due=0) ↔
      0<z ∧ x.due.amount + laterPart x.due - z=0 := by omega
  rw [h]

theorem aligns (r v x t u y) :
    observe r v x t u=some y ↔
    let m:=beforeEnd t u
    let z:=draw r v x m
    let c:=close x t u z
    let left:=x.funding.sent-z
    given x.pact x.funding m=true ∧ y.linked=related x ∧
    y.fund=⟨z,0,if c then 0 else left,if c then left else 0,c⟩ ∧
    y.present=x.due.amount-z ∧ y.future=laterPart x.due := by
  change observe r v x t u=some y ↔ _
  cases w : given x.pact x.funding (beforeEnd t u) with
  | false => simp [observe,w]
  | true =>
    rw [eq_comm]
    cases y
    simp [observe,w]

theorem consistent (r v x t u a) :
    settle r v x t u .none=some a ↔
    ∃ y, observe r v x t u=some y ∧ y.linked=true ∧ y.fund=a := by
  cases d : given x.pact x.funding (beforeEnd t u) <;> cases m : related x <;>
    cases b : close x t u (draw r v x (beforeEnd t u)) <;>
    simp [observe,settle,applicable,d,m,b,allocate,other]

theorem separate {r v x t u y} (h : observe r v x t u=some y) (m : y.linked=false) :
    y.present=x.due.amount ∧ y.fund.used=0 ∧ y.fund.held+y.fund.back=x.funding.sent ∧
    (∀ c, settle r v x t u c=none) := by
  obtain ⟨_,a,f,s,_⟩ := (aligns ..).mp h
  have b := a.symm.trans m
  have g : matchClaim x.pact x.due=false := by
    rw [Bool.eq_false_iff]
    intro k
    simp [matchClaim] at k
    simp [related,k] at b
  have z : draw r v x (beforeEnd t u)=0 := by simp [draw,covered,g]
  simp only [z] at f s
  simp only [f,s,Nat.sub_zero]
  cases close x t u 0 <;> simp [settle,applicable,b]

theorem position {r v x t u y} (h : observe r v x t u=some y) :
    y.present=(owed x.due y.fund.used).remaining ∧
    y.present+y.future=(owed x.due y.fund.used).outstanding ∧
    y.fund.used+y.fund.held+y.fund.back=x.funding.sent := by
  obtain ⟨_,_,f,b,c⟩ := (aligns ..).mp h
  have z : draw r v x (beforeEnd t u) ≤ x.due.amount ∧
      draw r v x (beforeEnd t u) ≤ x.funding.sent := by
    unfold draw
    split <;> omega
  simp only [f,b,c,(archived ..).1,(archived ..).2]
  split <;> exact ⟨trivial,by omega,by omega⟩

end Dogma.Reserve.Position
