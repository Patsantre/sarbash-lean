import Dogma.CreditorWindow
import Dogma.DocumentLossTests
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Redress.Cooperate.Window.Tests
open Writing.Trial
open Receipt.Trials (b)
open Fault.Trials (day)
def answer (d : Defence) (t := 20) :=
  (Writing.award given b .general bad (day t) d).map (fun z => (z.debtor,z.creditor,z.units))
def personal (s : Moment) (v : Evidence) := {(reason v) with personal:=⟨s,v⟩}
def other (s : Moment) (v : Evidence) := {receiver v with notResponsible:=⟨s,v⟩}
def via (s : Moment) (v : Evidence) := reason .yes [other s v]
def due := some (20,10,40)
def general (s : Moment) (v : Evidence) (t := 10) :=
  (recover .all Trials.delay 0 (day 3) (day t) (Trials.proof ⟨s,v⟩ []) (Trials.out 4)).map Bond.units

theorem beforeAndAfter :
    answer (via ⟨15,0⟩ .yes)=due ∧ answer (via ⟨15,1⟩ .yes)=none ∧
    answer (via ⟨15,0⟩ .no) 18=none ∧ answer (via ⟨15,1⟩ .no) 18=due ∧
    answer (personal ⟨15,0⟩ .yes)=due ∧ answer (personal ⟨15,1⟩ .yes)=none ∧
    answer (personal ⟨15,0⟩ .no) 18=none ∧ answer (personal ⟨15,1⟩ .no) 18=due ∧
    answer (via ⟨19,0⟩ .yes)=none ∧ answer (via ⟨19,1⟩ .yes)=due ∧
    answer (reason .yes [other ⟨15,0⟩ .yes,other ⟨15,1⟩ .no])=due ∧
    answer (reason .yes [other ⟨15,1⟩ .yes,other ⟨15,1⟩ .no])=none ∧
    answer (reason .yes [other ⟨15,0⟩ .conflict,other ⟨15,1⟩ .yes])=none ∧
    liable .all given.scene.b (day 20) ((via ⟨15,0⟩ .yes).atEvent ⟨15,1⟩)=.yes ∧
    liable .all given.scene.b (day 18) ((via ⟨15,0⟩ .no).atEvent ⟨15,1⟩)=.unknown ∧
    liable .all given.scene.b (day 20) ((via ⟨15,1⟩ .conflict).atEvent ⟨15,1⟩)=.conflict ∧
    general (day 2) .yes=some 40 ∧ general (day 3) .yes=none ∧
    general (day 8) .yes=none ∧ general ⟨8,1⟩ .yes=some 40 := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Cooperate.Window.Tests
