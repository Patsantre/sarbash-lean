import Dogma.WaitingScopedRun
import Dogma.WaitingShareTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
namespace Dogma.Verification.CitizenWait.Share.Scope.Probe
open Company (Notice)
open Examples (file letter pay atDay moves seven eight)

def marked (e : Evidence) (u : Nat × Nat) : Reading :=
  .portions e (fun a => if a=letter .fromPrincipal then some u else none)
def part := marked .yes (60,80)
def stops : List Gap := [⟨seven,⟨7,2⟩⟩]
def run (r : Reading) (f : File) (n : Nat) (t : Moment := eight) (b := true) :=
  analyze r b f (pay 60) stops n true t

def owed : Finding := ⟨⟨60,40,0⟩,[],some true⟩
def protectedPart : Finding := ⟨⟨60,40,0⟩,moves,some false⟩
def settledPart : Finding := ⟨⟨60,40,0⟩,[],some false⟩

theorem split (org : Bool) :
    run .whole (file org) 60=some owed ∧ run .whole (file org) 80=some owed ∧
    run part (file org) 59=some settledPart ∧ run part (file org) 60=some owed ∧
    run part (file org) 79=some owed ∧ run part (file org) 80=some protectedPart ∧
    run part (file org) 99=some protectedPart ∧ run part (file org) 100=none ∧
    run part (file org) 79 ⟨7,9⟩=some protectedPart ∧
    run part (file org) 99 seven true=some ⟨⟨60,40,0⟩,moves,some true⟩ ∧
    run part (file org) 99 seven false=some protectedPart ∧
    run part (file org) 99 ⟨7,2⟩=some protectedPart := by
  cases org <;> repeat' first | apply And.intro | rfl

def f := file true
def first := letter .fromPrincipal
def usingOne (a : Notice) := {f with notices:=[a]}

theorem identity :
    run part (usingOne (letter .fromPrincipal 4)) 60=some protectedPart ∧
    run part (usingOne {first with document:=36}) 60=some protectedPart ∧
    run part (usingOne {first with entry:={first.entry with deal:=82}}) 60=some protectedPart ∧
    run part (usingOne {first with entry:={first.entry with what:={first.entry.what with forKey:=72}}}) 60=some protectedPart ∧
    run part (usingOne {first with entry:={first.entry with uid:=51}}) 99=none ∧
    run part {f with notices:=[first,first]} 99=none ∧
    run part (usingOne (letter .sealed)) 60=none ∧
    run (.portions .yes (fun _ => some (60,80))) (usingOne (letter .sealed)) 60=some owed := by
  repeat' first | apply And.intro | rfl

theorem limits :
    run (marked .unknown (60,80)) f 60=none ∧ run (marked .no (60,80)) f 60=none ∧
    run (marked .yes (60,60)) f 60=none ∧ run (marked .yes (60,101)) f 99=none ∧
    run (.portions .yes (fun _ => none)) f 70 ⟨7,9⟩=some protectedPart ∧
    run (.portions .yes (fun _ => none)) f 70=none ∧
    run part {f with p:={f.p with handedByPrincipal:=true}} 80=some owed ∧
    run part {f with p:={f.p with agreementNames:=[3]}} 80=some owed ∧
    timeline part true f (pay 60) stops [(59,eight),(79,eight),(80,eight)]=
      [(true,[some settledPart,some owed,some protectedPart])] := by
  repeat' first | apply And.intro | rfl
end Dogma.Verification.CitizenWait.Share.Scope.Probe
