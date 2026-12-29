import Dogma.GuaranteeEffect
set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord.Window
open Guarantee.Review (point)
open Guarantee.Ledger (Payment allowed History)

theorem extendsTo {g a s t d} (h : Mutual g a s d) (time : s.through t=true) :
    Mutual g a t d := by
  obtain ⟨i,j,k,l,u,v,w⟩ := h
  exact ⟨i,j,k,l,by simp only [Moment.through_iff] at u time ⊢;omega,v,w⟩

theorem staysInside (x r) (h : Original x) (e : Item Payment)
    (m : e ∈ x.history) : separate r x e=false := by
  cases saved : separate r x e
  · rfl
  exfalso
  obtain ⟨a,b⟩ := (late ..).mp saved
  have time := ((Ledger.post_iff (text x) e.what.call x.cut e).mp
    (by simp [Ledger.applyTo,a])).2.2.2.2.2.2.1
  have u : e ∈ money x := List.mem_filter.mpr ⟨m,time⟩
  have g := h.2.2.2.2.2.2.2 e u
  rcases g with g|⟨k,v⟩
  · simp [g] at a
  rcases b with k'|⟨⟨d,i,j⟩,_⟩
  · omega
  have before := v d i ((formed_iff ..).mpr (extendsTo j time))
  have after : (point d.received).through e.time=true := j.2.2.2.2.1
  simp only [Moment.through_iff,Moment.before_iff] at before after;omega

theorem notLost (x r) (h : Original x) :
    audit r x=[] ∧ usable r x={x with assent:=none} := by
  have all (ys : History) (sub : ∀ e ∈ ys, e ∈ x.history) :
      ys.filter (separate r x)=[] ∧ ys.filter (fun e => !separate r x e)=ys := by
    induction ys with
    | nil => simp
    | cons e es ih =>
      obtain ⟨left,right⟩ := ih (fun u m => sub u (.tail _ m))
      simp [List.filter_cons,staysInside x r h e (sub e (.head _)),left,right]
  obtain ⟨u,v⟩ := all x.history (fun _ m => m)
  simp [audit,usable,u,v]

theorem fits {x} (h : Original x) (r) : Fit r x := by
  rw [Fit,(notLost x r h).2]
  obtain ⟨i,j,k,l,m,n,o,q⟩ := h
  refine ⟨n,i,j,k,l,m,n,o,fun e u => ?_⟩
  rcases q e u with a|⟨a,_⟩
  · exact .inl a
  · exact .inr ⟨a,by simp⟩

theorem old (x r) (h : Original x) (y) :
    question r x=some (y,paid x,[]) ↔ assess r x=some y := by
  have eq : Effective r x x.cut ↔ Agreed x ∧ (Back x ∨ r=.term ∧ x.needs=false) := Iff.rfl
  have iffOld : assess r x=some true ↔ Ended r x := by
    rw [ends,Ended,eq,(notLost x r h).2,and_iff_right h]
    exact Iff.rfl
  have yes : (y=true ↔ Ended r x) ↔ assess r x=some y := by
    rw [←iffOld,assess,if_pos ((admission ..).mpr h)]
    cases y <;> cases ended r .listed (summary x) <;> simp
  rw [complete,and_iff_right (fits h r),yes,(notLost x r h).1,(notLost x r h).2]
  simp [paid,text,money]

end Dogma.Guarantee.End.Accord.Window
