import Dogma.ForfeitCredit
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
namespace Dogma.Forfeit.Court.Work.Trials
open Redress.Fault.Trials (day)
def filed (n : Nat) : Proofs :=
  let f : Redress.Fault.Finding := ⟨⟨n,1⟩,.yes⟩
  {report true with heard:=⟨n,2⟩,requests:=[⟨33,7,10,true,⟨n,1⟩⟩],obvious:=f,extraordinary:=f,danger:=f}

theorem days :
    worked job (filed 0) 20 10=none ∧ worked job (filed 3) 20 10=none ∧
    worked job (filed 6) 20 10=none ∧
    worked job (filed 7) 20 10=some ⟨40,20,0,10,10⟩ ∧
    worked job {filed 7 with requests:=[]} 20 10=none ∧
    worked job {filed 7 with about:=⟨36,7,10,20⟩} 20 20=none ∧
    worked {job with price:={job.price with conduct:=.abstain}} (filed 7) 20 10=none ∧
    atRate {job with price:={job.price with conduct:=.abstain}} true 100 4=none ∧
    atRate {job with service:={job.service with object:=.money 1}} true 100 4=none ∧
    worked {job with paid:=day 8} (filed 7) 20 10=none ∧
    worked {job with delivered:=day 9} (filed 7) 20 10=none ∧
    worked {job with price:={job.price with key:=9}} (filed 7) 20 10=none ∧
    hear written job (filed 7) 8 20 10=none := by
  repeat' first | apply And.intro | rfl

theorem coins :
    let b := {job.price with units:=1001}
    let a := {job with price:=b}
    atRate a true 100 4=some 200200 ∧
    hear {written with price:=b} a (filed 7) 4 20 10=none ∧
    worked {job with otherCause:=true,sharedDays:=[3,4]} (report false) 15 15=some ⟨40,20,5,0,15⟩ ∧
    worked {job with otherCause:=true,sharedDays:=[3,4]} (report true) 15 10=some ⟨40,20,5,5,10⟩ := by
  decide
end Dogma.Forfeit.Court.Work.Trials
