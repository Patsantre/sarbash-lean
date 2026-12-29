import Dogma.PenaltySurvey
import Dogma.PenaltyOriginTests
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Forfeit.Law.File.Frequency.Trial
open Advance.Example (p act debt talk proposal reply draft contract legal)
open Source (issue)
open Redress.Fault.Trials (day)
def public (i : Key) (g : Trigger) : Clause :=
  ⟨i,{p with papers:={p.papers with draft:=none,law:=some {act with cause:=g}}},.law,g,legal⟩
def wording (g : Trigger) := {draft (day 2) with subject:=[(debt,g)]}
def privateClause (i : Key) (g : Trigger) : Clause :=
  ⟨i,{p with papers:={p.papers with draft:=some (wording g)}},.agreement,g,contract⟩
def several := [public 1 .delay,privateClause 2 .delay,public 3 .quality,public 4 .any,
  privateClause 5 .missing]
def more := [public 1 .delay,privateClause 2 .delay,public 3 .quality,
  privateClause 4 .quality,public 5 .delay]
def tied := [public 1 .delay,privateClause 4 .quality]
def quality := privateClause 4 .quality
def mixed := {quality with page:={quality.page with papers:={quality.page.papers with
  draft:=some {wording .quality with subject:=[(debt,.quality),(debt,.delay)]}}}}
theorem scope :
    summarize several=some ⟨5,2,true,true,false⟩ ∧
    summarize more=some ⟨5,3,true,true,true⟩ ∧
    summarize tied=some ⟨2,1,true,false,false⟩ ∧
    summarize (privateClause 3 .quality::tied)=some ⟨3,1,false,false,false⟩ ∧
    summarize (quality::tied)=none ∧ summarize [mixed]=none ∧
    summarize []=none ∧
    summarize [{quality with named:=.delay}]=none ∧
    summarize [{quality with rate:=legal}]=none := by
  repeat' first | apply And.intro | rfl
def flawed (x : Page) := {x with incident:={x.incident with
  late:=false,file:={x.incident.file with breach:={x.incident.file.breach with kind:=.defective}}}}
def publicQ := public 3 .quality
theorem sameIncident :
    issue quality.page .agreement=none ∧
    issue publicQ.page .law=none ∧
    issue (flawed quality.page) .agreement=some contract ∧
    issue (flawed publicQ.page) .law=some legal ∧
    issue (privateClause 2 .delay).page .agreement=some contract ∧
    issue (flawed (privateClause 2 .delay).page) .agreement=none ∧
    issue mixed.page .agreement=some contract ∧
    issue (flawed mixed.page) .agreement=some contract := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Law.File.Frequency.Trial
