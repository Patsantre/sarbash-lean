import Dogma.ForfeitConsensus
import Dogma.ForfeitFineTests
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12500000
namespace Dogma.Forfeit.Law.File.Fine.Tests
open Writing.Trials (sale office)
def unknown := {x with papers:={x.papers with proof:=.openForm}}
def charge (n : Nat) : Page :=
  {unknown with papers:={unknown.papers with law:=some ⟨sale,.delay,⟨n,0,none⟩,.yes⟩}}
def byLaw := {charge 7 with papers:={(charge 7).papers with draft:=none}}
def verdicts (a : Page) := (inquiry a).map Prod.snd

theorem record :
    answer unknown=[.owed 5,.owed 5,.owed 5] ∧
    verdicts unknown=[none,some (.owed 5),some (.owed 5),some (.owed 5)] ∧
    unanimous unknown=none ∧ unanimous x=some (.owed 5) ∧
    unanimous careful=some .excused ∧ unanimous {x with asOf:=⟨4,1⟩}=some .unresolved ∧
    unanimous {x with papers:={x.papers with proof:=.clash}}=none ∧
    unanimous {x with papers:={x.papers with proof:=.notProved}}=none ∧
    unanimous (sheet {office with separate:=false})=none := by
  repeat' first | apply And.intro | rfl

theorem rate :
    unanimous byLaw=some (.owed 7) ∧
    unanimous (charge 7)=some (.owed 7) ∧
    unanimous (charge 5)=some (.owed 5) ∧
    unanimous (charge 3)=none ∧
    verdicts (charge 3)=[some (.owed 3),some (.owed 5),some (.owed 5),some (.owed 5)] ∧
    unanimous {charge 7 with view:=.citation}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Law.File.Fine.Tests
