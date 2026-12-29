import Dogma.AlertLimit
import Dogma.AlertArrangementProof


set_option autoImplicit false
namespace Dogma.Personal.Alert.Arrangement.Joint
open Transfer.Collateral (Case titleOf)
open Transfer.Inheritance (simple cap)
open VolumeCheck (Meaning required asNominal)

def read (m : Meaning) (b : Case) (f : File) (p : Option Pact) (w : Basis) (v : View) (q : Bond) :=
  if f.p.obligation.bound=required m b ∧ f.p.amount≤required m b then
    offer b (asNominal b f) p w v q
  else none

theorem cleared (m b f p w v q r) : read m b f p w v q=some r ↔
    f.p.obligation.bound=required m b ∧ f.p.amount≤required m b ∧
    offer b (asNominal b f) p w v q=some r := by
  unfold read
  split
  · next h => simp [h.1,h.2]
  · next h => simp [← and_assoc,h]

theorem outside (m b f p w v q) (h : required m b < f.p.amount) :
    read m b f p w v q=none := by simp [read,Nat.not_le.mpr h]

theorem checkOne (m b f p w q r) (h : read m b f p w .byRequest q=some r)
    (d : Defect) :
    ∃ x, VolumeCheck.review m b (governing f p) w d q=some x ∧
      (d∈r.lostIssues ↔ x.barred=true) := by
  obtain ⟨i,j,l⟩ := (cleared ..).mp h
  have u := issuedRule _ _ _ _ _ _ _ l d
  have bar := sanctions _ _ _ _ _ _ _ l d
  obtain ⟨_,_,⟨z,e,g⟩,_⟩ := (issued ..).mp l
  have y : q=z.successor := by
    simp only [matchesDebt,Bool.and_eq_true,beq_iff_eq,and_assoc] at g
    exact g.2.2.2.1
  let t := excludedBy w .byRequest (atPayment (governing (asNominal b f) p)) d
  refine ⟨⟨simple b,cap b,q.units,t⟩,?_,?_⟩
  · apply (VolumeCheck.assessed ..).mpr
    refine ⟨?_,?_,z,e,y,t,?_,rfl⟩
    · cases p <;> exact i
    · cases p <;> exact j
    · cases p <;> exact u
  · rw [bar,u,Option.some.injEq]

theorem agrees (m b f p w q r) (h : read m b f p w .byRequest q=some r)
    (d : Defect) (x) (a : VolumeCheck.review m b (governing f p) w d q=some x) :
    d∈r.lostIssues ↔ x.barred=true := by
  obtain ⟨y,u,v⟩ := checkOne _ _ _ _ _ _ _ h d
  rw [a] at u
  cases Option.some.inj u
  exact v

end Dogma.Personal.Alert.Arrangement.Joint
