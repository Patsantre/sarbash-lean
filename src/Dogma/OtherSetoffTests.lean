import Dogma.OtherSetoffBook
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Dogma.Offset.Delegated.Terms.Tests
open Actor

def piece := offer true 60 8 60
def withTerm (s : Term) (t := piece) :=
  let d := presenting t
  {d with passive:={d.passive with term:=s}}

theorem correctSize :
    let z := some (Bal.mk 40 0 0 60)
    account {} (withTerm .missing) .sent .part endAt=none ∧
    openClaims (withTerm .demand) {}=none ∧
    applyTo {} (withTerm .missing) .sent .part endAt=z ∧
    applyTo {} (withTerm .demand) .sent .part endAt=z ∧
    applyTo {} (withTerm .missing) .sent .part ⟨10,0⟩=none ∧
    applyTo {} (withTerm .missing (offer true 59 8 60)) .sent .part endAt=none ∧
    applyTo {} (withTerm .demand) .sent .whole endAt=none ∧
    applyTo {} (withTerm .demand (grant true)) .sent .whole endAt=z := by
  intro z; repeat' first | apply And.intro | rfl

theorem authorityDate :
    let t := offer false 60 10 60
    applyTo {} (withTerm .missing t) .served .part endAt=none ∧
    applyTo {} (withTerm .demand t) .served .part endAt=none ∧
    applyTo {} (withTerm (.on ⟨8,1⟩) t) .served .part endAt=some ⟨40,0,0,60⟩ ∧
    applyTo {} (withTerm (.on ⟨8,1⟩) t) .sent .part endAt=none ∧
    applyTo {} (withTerm .demand (offer true 60 10 60)) .served .part endAt=some ⟨40,0,0,60⟩ ∧
    applyTo {} (withTerm .demand (offer true 60 10 60)) .sent .part endAt=none := by
  intro t; repeat' first | apply And.intro | rfl

def afterPayment (n offered : Nat) (uid := 22) (time : Moment := ⟨7,1⟩) : Book :=
  let t := offer true offered 8 offered
  let y := t.frame.principal
  let u := {t with frame:={t.frame with principal:={y with units:=100-n}}}
  let d := withTerm .missing u
  ⟨y,[⟨uid,17,time,⟨7,10,20,.money 1,n⟩⟩],
    {d with passive:={d.passive with b:=u.frame.principal}}⟩

def answer (b : Book) := report {} b .sent .part endAt

theorem remainder :
    answer (afterPayment 40 60)=[⟨.order,⟨10,1⟩,⟨0,0,40,60⟩⟩] ∧
    answer (afterPayment 41 60)=[] ∧
    answer (afterPayment 41 59)=[⟨.order,⟨10,1⟩,⟨0,1,41,59⟩⟩] := by
  repeat' first | apply And.intro | rfl

theorem attacks :
    let a := afterPayment 40 60
    let b := afterPayment 41 59
    answer {a with paid:=b.paid}=[] ∧
    answer (afterPayment 40 60 6)=[] ∧ answer (afterPayment 40 60 8)=[] ∧
    answer (afterPayment 40 60 17)=[] ∧ answer (afterPayment 40 60 22 ⟨8,1⟩)=[] ∧
    answer (afterPayment 40 60 22 ⟨9,1⟩)=[] ∧
    answer {a with paid:=[⟨22,17,⟨7,1⟩,⟨7,31,20,.money 1,40⟩⟩]}=[] ∧
    answer {a with paid:=[⟨22,17,⟨7,1⟩,⟨7,10,20,.money 2,40⟩⟩]}=[] := by
  intro a b; repeat' first | apply And.intro | rfl

end Dogma.Offset.Delegated.Terms.Tests
