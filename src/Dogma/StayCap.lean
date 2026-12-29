import Dogma.StayHistory
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
namespace Dogma.Personal.Stop
open Secondary.Means (could access)

theorem cappedStay (v r w p a t z) (h : atCut v r w p a t=some z) :
    z.stay.withheld≤a.bound ∧ z.stay.withheld≤z.stay.debt ∧
    z.stay.withheld + min a.bound (access r z.stay.debt z.stay.availableReverse)=
      min a.bound z.stay.debt := by
  have b := ((day_iff ..).mp h).2.2.2
  rw [b]
  have k := bounded .balance r w a.bound (a.debt.units-z.used)
    (if could a v p t then z.reverseLeft else 0)
  exact ⟨Nat.le_trans k.1 (Nat.min_le_left ..),Nat.le_trans k.1 (Nat.min_le_right ..),beforeCap ..⟩




theorem withoutNotice (r w p a t z) (h : atCut {} r w p a t=some z) (u : z.used=0) :
    picture r w p a t 0=some (z.stay,z.reverseLeft) := by
  obtain ⟨o,_,d,e⟩ := (day_iff ..).mp h
  simp [picture,compute,reduce,o,u,d,e]

theorem quiet (v r w p a t z) (h : atCut v r w p a t=some z)
    (u : z.used=0) (q : could a v p t=true) (full : a.debt.units=p.passive.b.units) :
    z.stay.withheld=min a.bound a.debt.units ∧ z.stay.debt=a.debt.units := by
  obtain ⟨_,_,d,e⟩ := (day_iff ..).mp h
  simp only [u,d,q,if_true,Nat.sub_zero,←full] at e
  rw [e]
  cases r <;> simp [sized,quote,access] <;> (repeat' split) <;> omega

namespace Small
def line (p : Offset.Pair) (k : Nat) :=
  {party p with bound:=k}
def stay (p : Offset.Pair) (k : Nat) :=
  atCut {} .uncovered .mayFile p (line p k) date
def hypothetical (p : Offset.Pair) (k : Nat) :=
  compute .uncovered .mayFile p (line p k) date 0

theorem examples :
    let x := claims 100 false
    let y := claims 30 false
    hypothetical x 99=some ⟨100,100,99,true⟩ ∧
    stay x 99=some ⟨0,100,⟨100,100,99,true⟩⟩ ∧
    stay x 100=some ⟨0,100,⟨100,100,100,true⟩⟩ ∧
    stay x 101=some ⟨0,100,⟨100,100,100,true⟩⟩ ∧
    stay x 0=none ∧ hypothetical x 0=none ∧
    stay y 50=some ⟨0,30,⟨100,30,0,true⟩⟩ ∧
    sized .covered .uncovered .mayFile 50 100 30=⟨100,30,30,true⟩ ∧
    stay y 90=some ⟨0,30,⟨100,30,20,true⟩⟩ ∧
    stay (Dated.record 10 none none Dated.at10) 90=some ⟨10,20,⟨90,20,20,true⟩⟩ ∧
    stay (Dated.record 30 none none Dated.at10) 90=some ⟨30,0,⟨70,0,0,true⟩⟩ ∧
    compute .uncovered .mayFile x {line x 99 with effective:=false} date 0=none ∧
    compute .uncovered .mayFile x {line x 99 with additional:=1} date 0=none := by
  intro x y;repeat' first | apply And.intro | rfl
end Small
end Dogma.Personal.Stop
