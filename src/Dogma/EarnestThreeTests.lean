import Dogma.EarnestThree
import Dogma.EarnestRightTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000
namespace Dogma.Earnest.Bargain.Trial
open Paper.Example (basket one third first second)
def offer : Terms := ⟨7,1,2,9,4,1,100,⟨8,2⟩,.afterDelivery⟩
def sign (w : Terms) (p : Person) : Signature := ⟨w,p,true,first,second⟩
def create (w : Terms) : Case := ⟨basket,w,[sign w 1,sign w 2],21,22,23,[]⟩
def x := create offer
def deadline := create {offer with clock:=.fixed}
def goods (j n : Nat) (t : Moment) := Exchange.sent (exchange x).first n j t
def p := goods 24 3 ⟨4,1⟩
def q := goods 25 1 ⟨5,2⟩
def y := {x with log:=[p,q]}
def part := {x with log:=[p]}
def d : Moment := ⟨9,1⟩
def now (x : Case) (t : Moment := d) := priceLeft x t d
def old := some (90,false)
def due := some (90,true)
def other := {x with marks:=[sign offer 1,sign {offer with product:=10} 2]}
def advance := {y with folder:=one}
theorem typical :
    now y second=none ∧ now y third=old ∧ now part=old ∧
    now y ⟨5,2⟩=old ∧ now y ⟨5,3⟩=due ∧ now y=due ∧
    now {y with log:=[p,{q with what:={q.what with recipient:=3}}]}=none ∧
    now {y with log:=[p,{q with uid:=23}]}=none ∧
    now deadline ⟨8,1⟩=old ∧ now deadline ⟨8,2⟩=due ∧ now x ⟨8,2⟩=old := by
  repeat' first | apply And.intro | rfl
theorem contract :
    evidence y third d=some ⟨10,some 7,true,true⟩ ∧
    supports x third d=true ∧ formed x d=true ∧
    supports other third d=true ∧ formed other d=false ∧ now other=none ∧
    evidence advance third d=some ⟨10,none,false,false⟩ ∧ now advance=due ∧
    now {y with marks:=[sign offer 1,{sign offer 2 with made:=⟨1,4⟩,available:=d}]}=none := by
  repeat' first | apply And.intro | rfl

open Right.Example (buyer seller kept)
theorem risk :
    Right.rights y.folder buyer d d=some kept ∧
    Right.rights x.folder seller d d=some Right.Example.y ∧
    Right.rights advance.folder buyer d d=none ∧
    Right.rights x.folder {seller with liable:=3} d d=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Earnest.Bargain.Trial
