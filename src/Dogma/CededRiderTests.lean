import Dogma.CededRiderLedger
import Dogma.CededRecordsTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
namespace Dogma.Cession.CededRecords.Rider.Probes
open CededRecords.Tests (first second info base limit after cut sign receive part dataRow)
def one := {first with terms:={first.terms with extra:=some .certifiedCopy}}
def two := {second with terms:={one.terms with key:=92},permitted:=true}
def pair := CededRecords.Tests.both
def paper := receive one (some .original)
def other := receive two (some .certifiedCopy)
def rightCopy := receive one (some .certifiedCopy)
def f := {base with lines:=[one,two,info],signs:=pair one ++ pair two, log:=[paper,other,dataRow]}
def addendum : Riders := {only:=pair one}
def act (h : File) (r := addendum) (v := Reading.strict) :=
  (check h r v).map fun z =>
    (z.share.acquired.b.units,z.share.prior.b.units,z.status,z.lines.map (·.map Entry.status))

theorem split :
    act f addendum .preserve=some (40,60,.yes,some [.delivered,.delivered,.delivered]) ∧
    act f=some (40,60,.no,some [.pending,.delivered,.delivered]) ∧
    (check f addendum .strict).map Result.mail=(check f addendum .preserve).map Result.mail ∧
    act {f with log:=[paper,other,other,dataRow]}=act f ∧
    act {f with log:=rightCopy::f.log}=act f addendum .preserve ∧
    act {f with log:=[rightCopy,dataRow]}=
      some (40,60,.no,some [.delivered,.pending,.delivered]) ∧
    act {f with logFull:=false}=some (40,60,.unknown,some [.unverified,.delivered,.delivered]) ∧
    act f {addendum with also:=pair one}=some (40,60,.conflict,none) := by
  repeat' first | apply And.intro | rfl

def fallbackAct (x : Signature) := act f {only:=[sign one 3,x]}
def withReceipt (x : Arrival) := act {f with log:=x::f.log}
theorem parties :
    act f {only:=[sign one 3]}=act f addendum .preserve ∧
    fallbackAct (sign two 6)=act f addendum .preserve ∧
    fallbackAct {sign one 6 with made:=after}=act f addendum .preserve ∧
    fallbackAct {sign one 6 with empowered:=false}=act f addendum .preserve ∧
    fallbackAct {sign one 6 with lot:=part 41}=act f addendum .preserve ∧
    withReceipt {rightCopy with recipient:=5}=act f ∧
    withReceipt {rightCopy with sender:=4}=act f ∧
    withReceipt {rightCopy with lot:=part 41}=act f ∧
    withReceipt {rightCopy with received:=after,known:=after}=act f addendum .preserve ∧
    (entry f addendum .strict one).missed=some .yes ∧
    (entry f addendum .preserve one).missed=some .no ∧
    (entry {f with log:={rightCopy with received:=after,known:=after}::f.log}
      addendum .strict one).missed=some .yes ∧
    (entry {f with log:=rightCopy::f.log} addendum .strict one).missed=some .no := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.CededRecords.Rider.Probes
