import Dogma.TakeoverStart
set_option autoImplicit false
set_option maxHeartbeats 5100000
namespace Dogma.Assumption.Takeover.Tests
open Secondary.Trials (call basic)
open Obligations.DebtAssumption (Decision)
open Cession.Archive (clock)
def early : Moment := ⟨1,0⟩
def now : Moment := ⟨2,1⟩
def late : Moment := ⟨2,2⟩
def a : Text :=
  ⟨⟨17,7,91,4,1,3,2⟩,Later.Trials.before,⟨true,true,true⟩,.subsidiary,none⟩
def sign (b : Text) (d : Moment) : List Signature := [⟨b,1,early⟩,⟨b,2,d⟩]
def file (b : Text) (d : Moment := early) (u:=Timing.same) : Case :=
  ⟨b,sign b d,.originalParties,u⟩
def simple := file a
def postponed (w : Moment) := file {a with delay:=some w}
def which (x : Case) := start x call.time
def old (x : Case) :=
  let t := clock call.time
  ((pact x.text).decide
    {completeThrough:=t,assents:=signatures x.text x.signed} t t).toOption.map
      (fun z => (z.mode,z.effective))
def other (b : Text) := which {simple with signed:=[⟨a,1,early⟩,⟨b,2,early⟩]}
theorem dates :
    switched simple early=basic 100 ∧
    which simple=some early ∧ which (file a ⟨2,0⟩)=some ⟨2,0⟩ ∧
    which (file a now)=some now ∧ which (file a now .later)=none ∧
    which (file a late)=none ∧ which (file a ⟨2,0⟩ .later)=some ⟨2,0⟩ ∧
    which (postponed ⟨2,0⟩)=some ⟨2,0⟩ ∧ which (postponed now)=some now ∧
    which (postponed late)=none ∧ which {postponed now with timing:=.later}=none ∧
    which (file {a with delay:=some early} now)=some now ∧
    old simple=some (.subsidiary,some (clock early)) ∧
    old (file a now)=some (.subsidiary,some (clock now)) ∧
    old (postponed now)=some (.subsidiary,some (clock now)) ∧
    old (postponed late)=some (.originalOnly,none) := by
  repeat' first | apply And.intro | rfl

def privateCase := file {a with business:={a.business with incoming:=false}}
theorem revision :
    other a=some early ∧ other {a with ref:={a.ref with version:=5}}=none ∧
    other {a with subject:={a.subject with units:=99}}=none ∧
    other {a with delay:=some now}=none ∧ other {a with clause:=.solidary}=none ∧
    which {simple with signed:=[⟨a,1,early⟩]}=none ∧
    which {simple with signed:=[⟨a,2,early⟩]}=none ∧
    which {simple with signed:=⟨a,3,early⟩::simple.signed}=none ∧
    which (file {a with ref:={a.ref with original:=2}})=none ∧
    which (file {a with ref:={a.ref with creditor:=9}})=none ∧
    which (file {a with subject:={a.subject with units:=0}})=none ∧
    which (file {a with subject:={a.subject with key:=12}})=none ∧
    which (file {a with subject:={a.subject with deal:=16}})=none ∧
    which (file {a with clause:=.ordinary})=none ∧
    which (file {a with business:={a.business with original:=false}})=none ∧
    which privateCase=some early ∧ which {privateCase with scope:=.allThree}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Tests
