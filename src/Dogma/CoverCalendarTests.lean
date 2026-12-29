import Dogma.CoverCalendar
import Dogma.CoverOptionsTests
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Dogma.Redress.Release.Worth.Ending.Consistency.Tests
open Ending.Tests (data notice final)
open Worth.Tests (book price)
open Sign.Tests (pos)

def gate (n m : Nat) : Delay.Span := ⟨data.o.lot,⟨0,1⟩,pos n,pos m,true,false⟩
def given (b : Delay.Span) :=
  {notice with c:={notice.c with facts:={data with barriers:=[b]}}}

def agrees (x : Act) :=
  let t := pos 10
  (Sign.reason (question x) t, Sign.reason (opinion x.c.facts x.b) t,
    verified x.c.facts t final, decision x final t,
    Options.result x final t .separate .indication .both .distinct .no)

def valid := (Evidence.yes,Evidence.yes,true,true,Evidence.no)
def missed := (Evidence.no,Evidence.no,false,false,Evidence.conflict)

theorem dates :
    agrees notice=valid ∧ agrees (given (gate 0 1))=valid ∧
    agrees (given (gate 1 2))=missed ∧ agrees (given (gate 2 3))=missed ∧
    agrees (given (gate 3 4))=valid ∧
    agrees (given {gate 2 3 with debt:={data.o.lot with key:=70}})=valid ∧
    agrees (given {gate 2 3 with prevents:=false})=valid ∧
    agrees (given {gate 2 3 with prevents:=false,justifiedHold:=true})=missed ∧
    review (given (gate 2 3)).c final (pos 10) .both .distinct=none := by
  repeat' first | apply And.intro | rfl

theorem noPurchase :
    verified book (pos 9) [price]=true ∧
    verified {book with barriers:=[gate 1 2]} (pos 9) [price]=false ∧
    verified {book with barriers:=[gate 2 3]} (pos 9) [price]=true ∧
    Delay.openAt (residual notice final (pos 10)) 0 (pos 4)=false ∧
    Delay.openAt (residual (given (gate 2 3)) final (pos 10)) 0 (pos 4)=true := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Worth.Ending.Consistency.Tests
