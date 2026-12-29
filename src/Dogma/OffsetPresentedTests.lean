import Dogma.OffsetPresentedSequence
import Dogma.OffsetMatureTests
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 48000
namespace Dogma.Offset.Register.Audit.Catalog.Presented.Trials
open Trial (debt act sent received several lot)



def left := debt 71 90 true 7 5
def right := debt 72 60 false 7 6
def letter (a b : Claim) (i := 32) (n := 60) : Hearing.File :=
  let f := act a b n i
  {f with d:={f.d with notice:={f.d.notice with time:=⟨4,0⟩}}}

def first := letter left right
def at5 := received first 45 0
def again := received first 46 0 132 6
def other := received first 47 1 133 6
def a := serial left.b
def b := serial right.b
def query (f : Hearing.File) (p : Policy := {}) : Case :=
  let g := letter f.d.active f.d.passive 33
  {s:=several f g, p:=p}
def base := query first
def sentDate : Policy := {law:={checkAt:=.sent}}
def at6 : Moment := ⟨6,1⟩
def display (q : Case) (es : List Event) (t := at6) :=
  (inspect q es t).map fun u =>
    (u.1,room u.2 (encode left),room u.2 (encode right))

def before (p : Policy) (f : Hearing.File) (e : Event) :=
  let c : Copy := ⟨f.d.notice.uid,f.d.notice.what⟩
  decideAct p {} e (copyOf f c) c.text.toParty (caseFile f)
def sixty := some ([Change.net 32 a b 60],30,0)
def zero := some ([Change.stop 32],90,60)

theorem extraPassive :
    left.b.key=right.b.key ∧ a≠b ∧ first.canPrepay=false ∧
    first.d.passive.permittedEarly=false ∧ before {} first at5=some (.stop 32) ∧
    before {law:={mature:=.symmetric}} first at5=some (.stop 32) ∧
    before {} {first with canPrepay:=true} at5=some (.net 32 a b 60) ∧
    display base [at5]=sixty ∧
    display (query first sentDate) [at5]=zero ∧
    display base [at5,again,other]=some ([.net 32 a b 60,.duplicate,.stop 33],30,0) := by
  repeat' first | apply And.intro | decide

def paid := {sent left.b 40 44 with time:=⟨4,1⟩}
def wrong := {paid with deal:=72}
def later := {first with d:={first.d with active:={left with term:=.on ⟨6,0⟩}}}

theorem throughTime :
    display base [paid,at5] ⟨4,1⟩=some ([.paid a 40],50,60) ∧
    display base [paid,at5]=some ([.paid a 40,.net 32 a b 50],0,10) ∧
    display base [wrong,at5]=none ∧ display base [at5,paid]=none ∧
    display base [at5,{again with time:=at5.time}]=none ∧
    display (query later) [at5,again,other]=some ([.stop 32,.duplicate,.net 33 a b 60],30,0) ∧
    display (query later) [at5,again,other] ⟨6,0⟩=some ([.stop 32,.duplicate],90,60) := by
  repeat' first | apply And.intro | rfl

def noSetting := {base with s:={base.s with entries:=[lot left,{lot right with setting:=none}]}}
def special := {left with permittedEarly:=true}
def early := query (letter special right) sentDate
def swapped := {early with s:={early.s with entries:=[{lot left with statute:=some (right.b,left.term)},lot right]}}
def untimed (t : Term) := query (letter {left with term:=t} right) sentDate
def missingRight := query {first with availableRight:=.unknown}
def absentRight := query {first with availableRight:=.no}
def missingPaper := {base with s:={base.s with sheets:=fun _ => none}}
def ban := {base with s:={base.s with bar:={agreement:=.yes}},facts:=(false,true)}

theorem qualifications :
    display noSetting [at5]=sixty ∧ display (untimed .missing) [at5]=sixty ∧
    display (untimed .demand) [at5]=sixty ∧ display early [at5]=sixty ∧
    display swapped [at5]=none ∧ display missingRight [at5]=none ∧
    display absentRight [at5]=zero ∧ display missingPaper [at5]=none ∧
    display ban [at5]=zero ∧ display {ban with facts:=(false,false)} [at5]=none ∧
    display (query (letter {left with expiry:=some ⟨4,1⟩} right)) [at5]=zero ∧
    display (query (letter left {right with bars:=[.alimony]})) [at5]=zero ∧
    display base [{at5 with what:=.delivery 132 9},again]=some ([.ignored,.net 32 a b 60],30,0) ∧
    display base [{at5 with deal:=71}]=none ∧
    display (query first {law:={view:={early:=.carryForward}}}) [at5]=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Register.Audit.Catalog.Presented.Trials
