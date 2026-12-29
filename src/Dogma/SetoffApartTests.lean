import Dogma.SetoffApartPlan
import Dogma.SetoffFormTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 20000
namespace Dogma.Offset.Delegated.Terms.Prospect.Draft.Apart.Probe
open Cases (smaller tenth paid)
def moved (m : Moment) : Form := {Cases.part with delegated:=Cases.part.delegated.map (atSend m)}
def early := moved ⟨8,0⟩
def mailed := text early 58

theorem gap :
    proposed {} .part early 58=[] ∧ select {} .part early 58=[smaller] ∧
    select {} .part Cases.part 58=[smaller] ∧ select {} .part early 57=[] ∧
    select {} .part early 59=[] ∧ select {} .whole early 58=[] ∧
    records {} .part mailed tenth=[] ∧
    records {} .part (delivered mailed tenth) ⟨9,9⟩=[] ∧
    records {} .part (delivered mailed tenth) tenth=[⟨.order,tenth,⟨1,2,41,58⟩⟩] ∧
    report {} (delivered mailed tenth) .sent .part tenth=[] := by
  repeat' first | apply And.intro | rfl

def modify (g : Foreign.Tender → Foreign.Tender) : Form :=
  {early with delegated:=early.delegated.map g}
def wrong := modify fun t => {t with frame:={t.frame with proposal:=
  {t.frame.proposal with what:={t.frame.proposal.what with giver:=34}}}}
def newOrder := modify fun t => {t with frame:={t.frame with directions:=t.frame.directions.map (fun d => {d with time:=⟨8,0⟩})}}

theorem chronology :
    select {} .part (moved ⟨8,2⟩) 58=[] ∧
    select {} .part (moved ⟨7,1⟩) 58=[] ∧
    select {} .part (moved ⟨7,2⟩) 58=[] ∧
    select {} .part wrong 58=[] ∧ select {} .part newOrder 58=[] ∧
    select {} .part {early with byParty:=34} 58=[] ∧
    select {} .part {early with paid:=[{paid with time:=⟨8,0⟩}]} 58=[] ∧
    select {} .part {early with paid:=[{paid with time:=⟨7,9⟩}]} 58=[smaller] ∧
    records {} .part (delivered mailed ⟨8,0⟩) tenth=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Delegated.Terms.Prospect.Draft.Apart.Probe
