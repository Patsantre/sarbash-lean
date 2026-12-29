import Dogma.LoanInstead
import Dogma.ActualReceiptTests
set_option autoImplicit false
namespace Dogma.Substitute.Receipt.Loan.Trials
open Bilateral (primary)
open Bilateral.History (atIssue)
open Bilateral.History.Trial (start)
open Receipt.Tests (loan)

def issuedAt (t : Moment) := {start with issue:={start.issue with time:=t}}
def validAt (t : Moment) (k := 14) : File :=
  let e := {loan.trace.receipt with time:=t,uid:=k}
  let a := {loan.offer with atTime:=⟨4,3⟩}
  {loan with offer:=a,library:=[a],trace:=⟨{e with time:=⟨4,5⟩},600,e⟩}

def now : Moment := ⟨9,1⟩
def r := validAt ⟨8,1⟩

theorem laterIssue :
    atIssue .exactAmount (issuedAt now) ⟨8,1⟩=none ∧
    atIssue .exactAmount (issuedAt now) now=some primary ∧
    read primary r now=some true ∧
    check (issuedAt now) r now=none ∧
    check (issuedAt ⟨4,4⟩) r now=none ∧
    check (issuedAt ⟨4,3⟩) r now=none ∧
    check (issuedAt ⟨4,2⟩) r now=some (primary,true) ∧
    check start r ⟨1,0⟩=none ∧ check start r ⟨4,5⟩=some (primary,false) ∧
    check start r ⟨8,0⟩=some (primary,false) ∧ check start r ⟨8,1⟩=some (primary,true) ∧
    check start (validAt ⟨4,5⟩) ⟨4,5⟩=some (primary,true) ∧
    check start loan ⟨12,4⟩=some (primary,true) := by
  repeat' first | apply And.intro | rfl

def stale (k : Key) := check start (validAt ⟨8,1⟩ k) now
theorem separateFacts :
    stale 1=none ∧ stale 8=none ∧ stale 600=none ∧ stale 15=some (primary,true) ∧
    check {start with key:=17} r now=none ∧
    check {start with terms:=none} r now=none ∧
    check {start with issue:={start.issue with deal:=12}} r now=none ∧
    check {start with issue:={start.issue with what:={start.issue.what with giver:=21}}} r now=none ∧
    check start {r with votes:=[⟨10,600⟩,⟨20,601⟩]} now=none ∧
    check start {r with trace:={r.trace with agreement:=601}} now=some (primary,false) ∧
    check start {r with trace:={r.trace with dispatched:={r.trace.dispatched with time:=⟨4,2⟩}}}
      now=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Substitute.Receipt.Loan.Trials
