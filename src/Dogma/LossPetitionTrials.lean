import Dogma.LossPetitionTiming
import Dogma.LossAtClosingTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Dogma.Personal.End.General.Damages.Pleading.Trials
open Damages.Tests (t root pay wrong)
def tomorrow : Moment := ⟨4,1⟩
def delayed : Case :=
  {root with
    closing:={root.closing with
      atDate:=tomorrow
      known:=tomorrow
      record:={root.closing.record with entry:={root.closing.record.entry with
        when:=tomorrow,known:=tomorrow}}}
    security:={root.security with surety:={root.security.surety with closes:=⟨5,0⟩}}
    terms:={root.terms with guaranty:={root.terms.guaranty with effectiveFrom:=4}}}


theorem oneSheet :
    read root .effective {} [Damages.Tests.petition 5]=(some (10,true),some (10,37)) ∧
    read root .effective {} [Damages.Tests.petition 5,Damages.Tests.petition 5]=(some (10,true),some (10,37)) ∧
    read {root with paid:=[pay 7]} .effective {} [Damages.Tests.petition 5]=(some (10,true),some (3,30)) ∧
    read root .effective {} [{Damages.Tests.petition 5 with paper:={(Damages.Tests.petition 5).paper with debt:=7}}]=
      (some (10,true),some (0,0)) ∧
    read root .effective {} [{Damages.Tests.petition 5 with original:=8}]=(some (10,false),some (0,0)) ∧
    read root .effective {} [{Damages.Tests.petition 5 with paper:={(Damages.Tests.petition 5).paper with target:=0}}]=
      (some (10,false),some (0,0)) ∧
    read root .effective {} [Damages.Tests.petition 9]=(some (10,false),some (0,0)) := by
  repeat' first | apply And.intro | rfl

theorem proofOrRight :
    read {root with facts:=wrong 6} .proved {} [Damages.Tests.petition 5]=(some (10,true),some (0,0)) ∧
    read {root with facts:=wrong 6} .effective {} [Damages.Tests.petition 5]=(some (10,true),some (10,37)) ∧
    read {root with facts:=wrong 6} .closing {} [Damages.Tests.petition 5]=(some (10,true),some (10,37)) ∧
    read delayed .proved {} [Damages.Tests.petition 5]=(some (10,true),some (0,0)) ∧
    read delayed .effective {} [Damages.Tests.petition 5]=(some (10,true),some (0,0)) ∧
    read delayed .closing {} [Damages.Tests.petition 5]=(some (10,true),some (10,37)) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.End.General.Damages.Pleading.Trials
