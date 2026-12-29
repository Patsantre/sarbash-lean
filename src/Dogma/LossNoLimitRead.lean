import Dogma.LossNoLimitProof
set_option autoImplicit false
namespace Dogma.Personal.End.General.Damages.Amount
open Pleading



def lodged (x : Case) (r : Reading) (ps : List Petition) :=
  ps.any fun p => p.original==x.security.original.key &&
    addressed x.security.surety (origin p) && timely r (cut x) p.paper &&
    decide (p.paper.lo<p.paper.hi)

def report (x : Case) (mode : Source) (a : Option Proof) (v : Rule)
    (r : Reading) (ps : List Petition) :=
  (lodged x r ps,a.bind fun t => money x mode t v r ps)

theorem lodged_iff (x r ps) : lodged x r ps=true ↔
    ∃ p ∈ ps, p.original=x.security.original.key ∧
    addressed x.security.surety (origin p)=true ∧ timely r (cut x) p.paper=true ∧
    p.paper.lo<p.paper.hi := by
  simp [lodged,List.any_eq_true,and_assoc]

theorem report_iff (x mode a v r ps n m) :
    (report x mode a v r ps).2=some (n,m) ↔
    ∃ t, a=some t ∧ RightAt x mode t v r ps n m := by
  cases a <;> simp [report,money_iff]

theorem positive {x mode a v r ps n m} (h : (report x mode a v r ps).2=some (n,m))
    (p : 0<n) : (report x mode a v r ps).1=true := by
  obtain ⟨t,rfl,b⟩ := (report_iff ..).mp h
  obtain ⟨u,i,_,j,_,_,_,ad,ti,k,lo,hi,_⟩ := acted ((money_iff ..).mpr b) p
  obtain ⟨_,_,_,⟨q,kd⟩,_⟩ := b
  have eq := ((Filing.docket_iff ..).mp kd).1.2.1.1
  apply (lodged_iff ..).mpr
  refine ⟨u,i,j,?_,ti,Nat.lt_of_le_of_lt lo hi⟩
  cases mode <;>
    simp only [addressed,bound,monetary,origin,Bool.and_eq_true,beq_iff_eq,and_assoc] at eq ad ⊢ <;>
    exact ⟨j.trans eq,ad.2⟩

theorem unclear (x a v r ps) : (report x .unclear a v r ps).2=none := by
  cases a <;> simp [report,money,readyAt,links,permitted]

theorem unsupported (x mode v r ps) : report x mode none v r ps=(lodged x r ps,none) := rfl

theorem unbounded {x a v r ps n m} (h : money x .noLimit a v r ps=some (n,m))
    (positive : 0<n) :
    x.terms.guaranty.totalPaymentLimit=none ∧
    (∃ s, Promise.recover x.terms (claim x) (cut x)=some s ∧ s.qty=x.loss.units) ∧
    m=min x.loss.units (Windup.atClose (account x).record).openAmount := by
  have b := (money_iff ..).mp h
  have t := terms _ _ b.1
  obtain ⟨s,w,_,q⟩ := (evidence _ _ _ _ _ _ _ _ h).2.1
  have e := b.2.2.2.2.2.2
  rw [if_pos positive] at e
  exact ⟨(t.resolve_left (by simp)).2,⟨s,w,by simpa [bound] using q⟩,e⟩

end Dogma.Personal.End.General.Damages.Amount
