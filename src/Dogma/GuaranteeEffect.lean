import Dogma.GuaranteeAccordFile




set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord.Window
open Guarantee.Ledger (allowed Payment History)
open Guarantee.Review (point)

def takes (r : Reading) (x : Case) (t : Moment) :=
  let stage := {x with cut:=t}
  agreement stage && (returned stage || (r==.term && !x.needs))

def Effective (r : Reading) (x : Case) (t : Moment) :=
  Agreed {x with cut:=t} ∧ (Back {x with cut:=t} ∨ (r=.term ∧ x.needs=false))

theorem takes_iff (r x t) : takes r x t=true ↔ Effective r x t := by
  simp [takes,Effective,exchange,returned,Back,List.any_eq_true]

def separate (r : Reading) (x : Case) (e : Item Payment) :=
  allowed (text x) x.cut e &&
    (decide ((text x).last<e.time.day) || takes r x e.time)

theorem late (r x e) : separate r x e=true ↔
    allowed (text x) x.cut e=true ∧ ((text x).last<e.time.day ∨ Effective r x e.time) := by
  simp [separate,takes_iff]

def audit (r : Reading) (x : Case) := x.history.filter (separate r x)
def usable (r : Reading) (x : Case) :=
  {x with assent:=none,history:=x.history.filter (fun e => !separate r x e)}

theorem classified (r x e) : e ∈ audit r x ↔
    e ∈ x.history ∧ allowed (text x) x.cut e=true ∧
      ((text x).last<e.time.day ∨ Effective r x e.time) := by
  simp [audit,List.mem_filter,late]

theorem exact (r x e) : e ∈ (usable r x).history ↔ e ∈ x.history ∧ e ∉ audit r x := by
  cases u : separate r x e <;> simp [usable,audit,List.mem_filter,u]

theorem both (r x e) (m : e ∈ x.history) :
    e ∈ audit r x ∨ e ∈ (usable r x).history := by
  by_cases k : e ∈ audit r x
  · exact Or.inl k
  · exact Or.inr ((exact ..).mpr ⟨m,k⟩)

def Fit (r : Reading) (x : Case) :=
  Trace.Admissible (money x) ∧ Original (usable r x)

def question (r : Reading) (x : Case) : Option (Bool × Nat × History) :=
  let a := usable r x
  if Trace.ordered (money x) && admitted a then
    some (paid a==x.limit || decide ((text x).last<x.cut.day) || takes r x x.cut,paid a,audit r x)
  else none

def Ended (r : Reading) (x : Case) :=
  paid (usable r x)=x.limit ∨ (text x).last<x.cut.day ∨ Effective r x x.cut

theorem complete (r x y n hs) : question r x=some (y,n,hs) ↔
    Fit r x ∧ (y=true ↔ Ended r x) ∧ n=paid (usable r x) ∧ hs=audit r x := by
  have same (a b : Bool) : a=b ↔ (b=true ↔ a=true) := by cases a <;> cases b <;> decide
  simp only [question,Fit,Ended]
  split
  · rename_i h
    simp only [Bool.and_eq_true,Trace.ordered_iff,admission] at h
    simp only [h,Option.some.injEq,Prod.mk.injEq,true_and]
    rw [same,Bool.or_eq_true,Bool.or_eq_true,takes_iff,beq_iff_eq,decide_eq_true_eq,or_assoc]
    simp [eq_comm (a:=n),eq_comm (a:=hs)]
  · rename_i h
    simp only [Bool.and_eq_true,Trace.ordered_iff,admission] at h
    simp [h]

theorem missing (r x) : question r x=none ↔ ¬Fit r x := by
  simp [question,Fit,Trace.ordered_iff,admission]

theorem independent {r x n y hs} (h : question r x=some (y,n,hs))
    (u : n=x.limit ∨ (text x).last<x.cut.day) : y=true := by
  obtain ⟨_,g,rfl,_⟩ := (complete ..).mp h
  exact g.mpr (u.imp_right Or.inl)

end Dogma.Guarantee.End.Accord.Window
