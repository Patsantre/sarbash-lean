import Dogma.PledgeDeedDates
import Dogma.PledgeTenderLimit
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance

theorem boundStatus (w l i x r m xs) (h : considerRider w l i x r m=some xs) :
    x.instrument=i.file.payment.i.id ∧ i.facts.citizen=i.file.payment.i.citizen ∧
    r.term.instrument=i.file.payment.i.id := by
  unfold considerRider at h
  split at h
  · rename_i ok
    obtain ⟨a,c⟩ := (binding_iff ..).mp (((Bool.and_eq_true ..).mp ok).2)
    exact ⟨a.1,a.2.1,c _ rfl⟩
  contradiction

theorem citizenLoss (w l i x r m xs) (h : considerRider w l i x r m=some xs)
    (applies : Applies i.facts r.term) (ended : i.facts.event=.ended)
    (d e) (row : (d,e)∈xs) :
    (i.file.payment.i.citizen=true ↔ d.applies=.void ∧ e.applies=.void) ∧
    (i.file.payment.i.citizen=false ↔ d.applies=.agreed r.term.term ∧ e.applies=.agreed r.term.term) := by
  obtain ⟨_,status,_⟩ := boundStatus _ _ _ _ _ _ _ h
  obtain ⟨_,_,_,_,_,_,v,u⟩ := ((rider_iff ..).mp ⟨xs,h,row⟩).2
  rw [v.2.1,u.2.1,and_self,and_self,void_iff,agreed_iff]
  simp [applies,ended,status]

namespace Checked
open Sample
set_option maxHeartbeats 12000000
set_option maxRecDepth 21000

def unit := Trial.lost 1 1 1 1 0
def conflict := {citizen unit with facts:=unit.facts}
def moveTo (i : Input) :=
  let f := i.file.payment
  let p := {f with i:={f.i with id:=101},move:={f.move with id:=101},paid:={f.paid with basis:=101}}
  {i with file:={i.file with payment:=p}}
def ask (i : Input) (x:=expected 1) (r:=additional) :=
  (considerRider .start Lost.law i x r .shortfall).map fun xs =>
    xs.map fun u => (u.1.applies,u.1.payable)
def expectation := {expected 1 with instrument:=101}
def other := {additional with term:={additional.term with instrument:=101}}

theorem cases :
    ask unit=some [(.agreed .unchanged,some 1)] ∧
    ask (citizen unit)=some [(.void,some 0)] ∧
    ask conflict=none ∧ ask {unit with facts:=(citizen unit).facts}=none ∧
    ask (moveTo unit)=none ∧ ask (moveTo unit) expectation=none ∧
    ask (moveTo unit) (expected 1) other=none ∧
    ask (moveTo unit) expectation other=some [(.agreed .unchanged,some 1)] ∧
    ask (moveTo (citizen unit)) expectation other=some [(.void,some 0)] := by
  repeat' first | apply And.intro | rfl

def dropTo (n : Nat) :=
  let p := Trial.part (some 4)
  {p with facts:={p.facts with now:={p.facts.now with netSaleProceeds:=n}}}
theorem differentPrices :
    Trial.summary (dropTo 6)=[(1,1,0,5)] ∧
    Trial.summary (dropTo 5)=[(1,0,1,4)] := by
  repeat' first | apply And.intro | rfl
end Checked
end Dogma.Personal.Transfer.Collateral.Damage.Reliance
