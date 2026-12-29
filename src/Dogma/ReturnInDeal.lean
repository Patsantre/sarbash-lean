import Dogma.GuaranteeClosing



set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord.Closing.InDeal
open Ledger (Payment)

def entry (c : Case) : File := ⟨c,c.assent,none⟩

theorem choice (r c t) : voluntary r (entry c) t=true ↔
    Agreed {c with cut:=t} ∧ Back {c with cut:=t} := by
  have p : Agreed {c with cut:=t} → Condition (entry c) t := fun h => .inr h
  have z : ¬Renounced (entry c) t := by simp [Renounced,entry]
  rw [choice_iff]
  constructor
  · rintro ⟨a,b⟩
    have e := a.resolve_left z
    exact ⟨e,b.resolve_right (fun k => k.2 (p e))⟩
  · exact fun h => ⟨.inr h.1,.inl h.2⟩

theorem aside_iff (r c e) : e ∈ audit r (entry c) ↔
    e ∈ c.history ∧ 0<e.what.units ∧ Ledger.allowed (text c) c.cut e=true ∧
    ((text c).last<e.time.day ∨
      (Agreed {c with cut:=e.time} ∧ Back {c with cut:=e.time})) := by
  rw [classified,←choice_iff,choice]
  rfl

def valid (r : Reading) (c : Case) :=
  Guarantee.Register.keys c.requests && Trace.ordered (money c) && admitted (used r (entry c))
def Fit (r : Reading) (c : Case) :=
  Guarantee.Register.Separate c.requests ∧ Trace.Admissible (money c) ∧ Original (used r (entry c))

def report (r : Reading) (c : Case) :=
  let x := entry c
  if valid r c then some (reasons r x c.cut,paid (used r x),audit r x) else none

theorem fit_iff (r c) : valid r c=true ↔ Fit r c := by
  simp [valid,Fit,Guarantee.Register.keys_iff,Trace.ordered_iff,admission,and_assoc]

theorem complete (r c y n hs) : report r c=some (y,n,hs) ↔
    Fit r c ∧ (y=true ↔ n=c.limit ∨ (text c).last<c.cut.day ∨ (Agreed c ∧ Back c)) ∧
    n=paid (used r (entry c)) ∧ hs=audit r (entry c) := by
  have e : reasons r (entry c) c.cut=true ↔
      paid (used r (entry c))=c.limit ∨ (text c).last<c.cut.day ∨ (Agreed c ∧ Back c) := by
    simp only [reasons,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,choice,or_assoc]
    rfl
  constructor
  · intro h
    simp only [report] at h
    split at h
    · rename_i v
      cases h
      exact ⟨(fit_iff ..).mp v,e,rfl,rfl⟩
    · contradiction
  · rintro ⟨f,p,rfl,rfl⟩
    have v := (fit_iff ..).mpr f
    have eq : reasons r (entry c) c.cut=y := by
      have k := e.trans p.symm
      cases y <;> cases h : reasons r (entry c) c.cut <;> simp [h] at k ⊢
    simp [report,v,eq]

inductive Document where
  | separate (x : File)
  | combined (c : Case)
def evaluate (r : Reading) : Document → Option (Bool × Nat × List (Item Payment))
  | .separate x => Closing.report r x
  | .combined c => report r c
theorem previous (r x) : evaluate r (.separate x)=Closing.report r x := rfl
theorem expiry {r c y n hs} (h : evaluate r (.combined c)=some (y,n,hs))
    (q : n=c.limit ∨ (text c).last<c.cut.day) : y=true := by
  apply ((complete ..).mp h).2.1.mpr
  exact q.imp_right Or.inl
end Dogma.Guarantee.End.Accord.Closing.InDeal
