import Dogma.AssignmentLocalResult
import Dogma.AssignmentCaseTests
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 42000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers.Local.Tests
open Forms LocalKey
open Papers.Trials (caseOf base claim yes)
open Verified.Trial (cap)

def numbered (j := 7) (d := 18) : Docket :=
  let f := base.f
  caseOf {f with counter:={f.counter with b:={f.counter.b with key:=j,deal:=d}}}

def paper (m := 40) (j := 7) (d : Option Deal := some 18) : Document :=
  let a := statement m
  ⟨{a with what:={a.what with active:=j}},d⟩

def balancesOf (x : Docket) (a : Document) :=
  match answer x a with
  | .ok (.ok (.ok (.posted s z))) => some (z.cash,s.prior.b.units,z.left,z.counter,z.net)
  | _ => none

def pair := numbered 7
def doc := paper 40
def cover := named pair.f
def limitedBy (m k : Nat) := {pair with controls:=cap m 10 k}
def watch (a : Accepted) (consent := true) := risk pair .accepted [a] consent
def missingLink (d : Option Deal) := paper 40 7 d

theorem unrelated :
    claim pair=.ok (30,60) ∧
    possible pair=.ok (.ok .no) ∧ Papers.Trials.net pair doc.n=none ∧
    answer base (paper 40 9 none)=.error .missing ∧
    balancesOf base (paper 40 9 (some 18))=yes ∧
    balancesOf pair doc=yes ∧ balancesOf (numbered 8) (paper 40 8)=yes ∧
    balancesOf (numbered 999) (paper 40 999)=yes ∧
    balancesOf pair (paper 51)=some (10,30,10,0,50) ∧
    opportunity pair=.ok (.ok (.ok .yes)) ∧ (inspect pair none [] .unknown).response=none ∧
    (inspect pair none [] .unknown).general=.ok (.ok (.ok .yes)) ∧
    answer pair (missingLink none)=.error .missing ∧ answer pair (missingLink (some 17))=.error .wrong ∧
    answer pair (paper 40 8)=.error .wrong ∧ answer base (paper 40 9 (some 19))=.error .wrong ∧
    answer pair {doc with n:={doc.n with deal:=18}}=.error .wrong ∧
    answer pair {doc with n:={doc.n with what:={doc.n.what with passive:=8}}}=.error .wrong ∧
    answer (numbered 7 17) doc=.error .duplicate ∧
    opportunity (numbered 7 17)=.error .duplicate ∧
    (inspect (numbered 7 17) none [] .yes).acquired=title base := by
  repeat' first | apply And.intro | rfl

theorem agreement :
    answer (limitedBy 3 7) doc=.ok (.ok (.ok .prohibited)) ∧
    balancesOf (limitedBy 3 7) (paper 3)=some (10,30,57,47,3) ∧
    opportunity (limitedBy 3 7)=.ok (.ok (.ok .yes)) ∧ opportunity (limitedBy 0 7)=.ok (.ok (.ok .no)) ∧
    balancesOf (limitedBy 0 8) doc=yes ∧
    opportunity {pair with bars:=base.bars}=.ok (.error .counter) ∧
    opportunity {pair with bars:=(numbered 8).bars}=.ok (.error .counter) ∧
    watch cover=.ok (.ok (.ok .no)) ∧ watch cover false=.ok (.ok (.ok .yes)) ∧
    watch {cover with opposite:={cover.opposite with units:=3}}=.ok (.ok (.ok .no)) ∧
    watch {cover with opposite:={cover.opposite with deal:=19}}=.ok (.ok (.ok .yes)) ∧
    watch {cover with opposite:={cover.opposite with key:=8}}=.ok (.ok (.ok .yes)) ∧
    watch {cover with transferred:={cover.transferred with deal:=18}}=.ok (.ok (.ok .yes)) ∧
    (inspect pair (some doc) [cover] .unknown).byAgreement=
      [(false,.ok (.ok (.ok .yes))),(true,.ok (.ok (.ok .no)))] ∧
    (inspect pair (some doc) [cover] .conflict).byAgreement=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Triangle.ByAssignment.Current.Papers.Local.Tests
