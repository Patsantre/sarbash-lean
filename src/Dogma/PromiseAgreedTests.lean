import Dogma.PromiseAgreed
import Dogma.PromiseTriangleTests
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
namespace Dogma.Personal.Promise.Triangle.Agreed.Tests
open Dogma.Personal.Promise.Triangle.Tests (pact q)
def atDate (n : Option Nat) (d : Moment) :=
  let w := pact n
  {w with giver:={w.giver with date:=d}}
def late := atDate (some 19) ⟨3,0⟩
def read (w : Writing) (p := Backing.Schedule.Tests.price 26) :=
  (examine w p ⟨12,0⟩).map (fun z => (z.2.account.openAmount,z.2.request))

theorem amountDue :
    review late (Backing.Schedule.Tests.price 26) ⟨12,0⟩=none ∧
    read late=some (34,some (q 19)) ∧ read (exchange late)=read late ∧
    read {late with motive:=.request, side:=some ⟨1,0,5,some 2⟩}=read late ∧
    read (atDate (some 19) ⟨2,0⟩)=read late ∧
    read (atDate (some 19) ⟨12,0⟩)=read late ∧
    read (atDate (some 19) ⟨12,1⟩)=none ∧
    read (atDate none ⟨3,0⟩)=some (34,some (q 34)) ∧
    read (atDate (some 36) ⟨3,0⟩)=some (34,some (q 34)) ∧
    read late (Backing.Schedule.Tests.price 60)=some (0,none) := by
  repeat' first | apply And.intro | rfl
theorem onlyAgreed :
    read {late with giver:={late.giver with terms:=(pact (some 20)).giver.terms}}=none ∧
    read {late with giver:={late.giver with who:=0}}=none ∧
    read {late with beneficiary:={late.beneficiary with who:=2}}=none ∧
    read late {Backing.Schedule.Tests.price 26 with price:={(Backing.Schedule.Tests.price 26).price with source:=52}}=none ∧
    read late {Backing.Schedule.Tests.price 26 with last:=⟨11,1⟩}=none ∧
    read (atDate (some 0) ⟨3,0⟩)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Promise.Triangle.Agreed.Tests
