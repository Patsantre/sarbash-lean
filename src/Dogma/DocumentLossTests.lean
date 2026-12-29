import Dogma.DocumentLoss
import Dogma.CreditorTrials

set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Writing.Trial
open Receipt.Trials
open Fault.Trials (day)

def given := flat lost .explain
def bad : Episode := ⟨⟨response,.explain⟩,⟨16,17,17,10,20,day 17,true,1,40⟩⟩
def report (f : Receipt.Facts) (e : Episode) (d : Defence) :=
  (award f b .general e (day 20) d).map (fun z => (z.debtor,z.creditor,z.units))
def reason (u : Evidence) (ds : List Agent := []) : Defence :=
  ⟨⟨day 16,u⟩,ds,some (day 19)⟩
def receiver (u : Evidence) : Agent := ⟨33,20,17,17,.law,true,⟨day 16,u⟩⟩
def byAgent (ds : List Agent) := report given bad (reason .yes ds)
def corrected (when_ : Moment) :=
  {given with reply:=some ⟨{response with whenAt:=when_},some 100,true,none⟩}

theorem afterPayment :
    Receipt.late given b .general = true ∧
    (Receipt.after given.scene).openAmount=0 ∧
    report given bad (reason .no)=some (20,10,40) ∧
    report given bad (reason .yes)=none ∧
    report given {bad with loss:={bad.loss with linked:=false}} (reason .no)=none ∧
    report given {bad with loss:={bad.loss with victim:=30}} (reason .no)=none ∧
    report given {bad with refusal:={bad.refusal with act:=.issue}} (reason .no)=none ∧
    report given {bad with loss:={bad.loss with atTime:=day 15}} (reason .no)=none ∧
    report (corrected ⟨15,1⟩) bad (reason .no)=none ∧
    Receipt.late (corrected ⟨15,4⟩) b .general=false ∧
    report (corrected ⟨15,4⟩) bad (reason .no)=some (20,10,40) ∧
    award given b .general bad (day 18) (reason .unknown)=none ∧
    report given bad (reason .unknown)=some (20,10,40) := by
  repeat' first | apply And.intro | rfl

theorem receiverConflict :
    byAgent [receiver .yes,receiver .no]=none ∧
    byAgent [receiver .no,receiver .yes]=none ∧
    byAgent [receiver .conflict]=none ∧
    byAgent [receiver .yes,receiver .unknown]=none ∧
    byAgent [receiver .yes,{receiver .no with who:=34}]=some (20,10,40) ∧
    byAgent [receiver .yes,{receiver .no with deal:=18}]=none ∧
    byAgent [receiver .no,{receiver .yes with notResponsible:=⟨day 20,.yes⟩}]=some (20,10,40) ∧
    Trials.responsible .all (Trials.proof Fault.Trials.yes
      [Trials.person Fault.Trials.yes,Trials.person Fault.Trials.no])=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Cooperate.Writing.Trial
