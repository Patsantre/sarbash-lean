import Dogma.PenaltyOrigin
import Dogma.FaultTrials
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 19000
namespace Dogma.Forfeit.Law.File.Advance.Example
open Redress.Fault.Trials (day yes)
open Obligations.Penalty (Selected)
def debt : Bond := ⟨17,40,8,.agreement,1,2,.doAct,.thing 9,1⟩
def talk : Pressure.Situation := ⟨debt,11,12,9,day 6⟩
def proposal : Item Pressure.Message :=
  ⟨1,40,day 1,Pressure.say talk .propose 1 2 7⟩
def reply (t : Moment) : Item Pressure.Response := ⟨2,40,t,⟨1,proposal.what,2,1,true⟩⟩
def draft (t : Moment) := Pressure.offer talk proposal (some (reply t)) .signed
def act : Statute := ⟨debt,.delay,Pressure.fixed 9,.no⟩
def breach (e : Moment) : Redress.Fault.File :=
  ⟨Redress.Fault.Trials.info true,⟨debt,e,.missing⟩,⟨e,.yes⟩,none,
    ⟨⟨e,.yes⟩,⟨e,.yes⟩⟩,[],some (day 6)⟩
def page (a e : Moment) (t : Moment) : Page :=
  ⟨.author,⟨none,some (draft t),.established,a,none,1⟩,⟨debt,e,[],[]⟩,⟨breach e,1,true⟩,day 6⟩
def received (v : View) (a e t : Moment) :=
  negotiated v (page a e t) talk proposal (reply t) .signed
def contract : Selected := ⟨.contract,Pressure.fixed 7⟩
def legal : Selected := ⟨.statute,Pressure.fixed 9⟩
def law : Page := {page (day 4) (day 4) (day 2) with
  papers:=⟨some act,none,.established,day 4,none,1⟩}
def rule (t : Moment) : Founding := .statute (printed law act) t

theorem sameWords :
    draft (day 2)=draft (day 5) ∧
    Source.issue (page (day 4) (day 4) (day 2)) .agreement=some contract ∧
    Source.issue (page (day 4) (day 4) (day 5)) .agreement=some contract ∧
    received .madeBefore (day 4) (day 4) (day 2)=some contract ∧
    received .madeBefore (day 4) (day 4) (day 5)=none ∧
    received .inForceBefore (day 4) (day 4) (day 2)=none ∧
    received .inForceBefore (day 3) (day 4) (day 2)=some contract := by
  repeat' first | apply And.intro | rfl
theorem positions :
    received .madeBefore ⟨4,1⟩ ⟨4,2⟩ ⟨4,1⟩=some contract ∧
    received .madeBefore ⟨4,1⟩ ⟨4,2⟩ ⟨4,2⟩=none ∧
    received .madeBefore ⟨4,1⟩ ⟨4,2⟩ ⟨4,3⟩=none ∧
    received .inForceBefore ⟨4,1⟩ ⟨4,2⟩ ⟨4,1⟩=some contract ∧
    received .madeBefore ⟨4,3⟩ ⟨4,2⟩ ⟨4,1⟩=none := by
  repeat' first | apply And.intro | rfl
theorem statute :
    select .madeBefore law (rule (day 2))=some legal ∧
    select .inForceBefore law (rule (day 2))=none ∧
    select .madeBefore law (rule (day 4))=none ∧
    select .madeBefore law (.missing .law)=none ∧
    select .madeBefore law (.statute {printed law act with coin:=2} (day 2))=none := by
  repeat' first | apply And.intro | rfl
def p := page (day 3) (day 4) (day 2)
def d : Signature := ⟨1,day 1,printed p (draft (day 2)),.yes⟩
def c : Signature := ⟨2,day 2,d.original,.yes⟩
def ask (a b) := select .madeBefore p (.consent a b)
theorem signatures :
    ask d c=some contract ∧ ask c d=none ∧
    ask d {c with original:={c.original with coin:=2}}=none ∧
    ask d {c with signed:=.unknown}=none ∧
    ask d {c with original:={c.original with first:=day 2}}=none ∧
    ask d {c with original:={c.original with content:={c.original.content with tariff:=Pressure.fixed 8}}}=none ∧
    negotiated .madeBefore p talk proposal {(reply (day 2)) with what:={(reply (day 2)).what with proposal:=2}} .signed=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Law.File.Advance.Example
