import Dogma.OriginalOffer
import Dogma.LaterReceiptsTests
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Trials
open Receipt Trial Redress Tests

def mark (e : Entry) (d := paper) := {e with papers := {e.papers with original := some d}}
def debt (f : File) := {f with mode := ⟨.last,.always⟩}
def two (f : File) (u := mark a) (v := mark b) (ss : List Sheet := []) : Ledger :=
  ⟨debt f,[u,v],ss⟩

def slips (l : Ledger) := (check l).map fun x =>
  ((status .atReceipt l x).left,(l.entries.zip x.reports).map fun p =>
    let n := pending .atReceipt l x.base p.1 p.2
    (n.signed,n.original,p.2.delivered))

theorem twoRequests :
    register (two (hundred 4)) = none ∧
    slips (two (hundred 4)) = some (20,[(true,false,none),(true,false,none)]) ∧
    slips (two (hundred 6) (mark (firstAt 5))) = some (20,[(false,false,none),(true,false,none)]) ∧
    slips (two (hundred 6) (mark (firstAt 5)) (mark last)) =
      some (20,[(false,false,none),(false,false,none)]) ∧
    slips (two (file 4)) = some (0,[(true,false,none),(true,true,none)]) ∧
    slips (two (file 6) (mark (firstAt 5)) (Checks.submit 3 43 4 6 43 6)) =
      some (0,[(false,false,none),(false,false,some 6)]) := by
  repeat' first | apply And.intro | rfl

theorem noCollision :
    slips (two (hundred 6) endorsed) = none ∧
    slips (two (hundred 6) (mark a) (mark b {paper with atTime:=atPos 2})) = none ∧
    slips (two (hundred 6) (mark a) (mark b {paper with issuedTo:=21})) = none ∧
    slips (two (hundred 6) (mark a) (mark a)) = none ∧
    slips (two (hundred 6) (mark a) (mark b) [{s with number:=6}]) = none ∧
    slips (two (hundred 6) (mark a) (mark b) [onPaper]) =
      some (20,[(false,false,none),(true,false,none)]) := by
  repeat' first | apply And.intro | rfl

def refusal := doc .handBack true
def offered (o := refusal) (e := mark a) (p : Option Protest := none) (t := 6) : Input :=
  ⟨⟨debt (hundred t),[e],[]⟩,p,some o⟩
def hold (i : Input) (scope := Scope.own) :=
  (examine .atReceipt scope .general i).bind Result.protectedPart
def covers (n : Nat) := (hold (offered)).any (fun z => z.covers n)
def protected63 : Option Delay.Part := some ⟨37,100⟩
def corrected := {refusal with reply:=some ⟨(reply 3 63 6).address,none,false,some ⟨6,true,none⟩⟩}

theorem stillHeld :
    (evaluate .atReceipt .own .general (offered)).bind Result.protectedPart = none ∧
    hold (offered) = protected63 ∧ hold (offered) .carry = protected63 ∧
    covers 36 = false ∧ covers 37 = true ∧ covers 99 = true ∧ covers 100 = false ∧
    hold (offered {refusal with ready:=false}) = none ∧
    hold (offered (doc .handBack false)) = none ∧
    hold (offered (doc .explain false)) = protected63 ∧
    hold (offered (doc .issue true)) = protected63 ∧
    hold (offered (doc .handBack true 7)) = none ∧
    hold (offered corrected (mark a) none 5) = protected63 ∧
    hold (offered corrected) = none := by
  repeat' first | apply And.intro | rfl

theorem conflict :
    inspect (offered refusal endorsed) = none ∧
    inspect (offered refusal (mark a {paper with atTime:=atPos 2})) = none ∧
    inspect (offered refusal (firstAt 5)) ≠ none ∧
    hold (offered proposal (mark a) (some (deny 2 3 .issue (some 6)))) = none ∧
    hold (offered proposal (mark a) (some (deny 2 3 .issue (some 6)))) .carry = protected63 ∧
    hold (offered refusal (mark a) (some (deny 2 3 .issue (some 6)))) .carry = protected63 ∧
    examine .atReceipt .own .general (offered refusal a) =
      evaluate .atReceipt .own .general (offered refusal a) := by
  repeat' first | apply And.intro | rfl | exact fun h => by cases h

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Trials
