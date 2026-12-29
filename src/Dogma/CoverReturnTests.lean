import Dogma.CoverNet
import Dogma.RecoveryFiguresTests
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Dogma.Redress.Release.Worth.Ending.Tests
open Worth.Tests (bought other art price got spent repay)
open Sign.Tests (pos note)

def data : Study := {Worth.Tests.bought with payback:=price.uid,reckoning:=pos 8}
def letter : Item Refusal := ⟨41,7,pos 4,note⟩
def notice : Act := ⟨art data,other,.yes,some letter⟩
def record (n : Nat) : Item Review := ⟨42,7,pos 5,⟨41,price.uid,0,1,n,true⟩⟩
def file (n : Nat) : Request := ⟨notice,price,some (record n)⟩
def secondPart := [{spent with time:=pos 3},{got with time:=pos 6}]
def initial := price::secondPart
def give (u n : Nat) := Exchange.sent (refund data) n (u+70) (pos u)
def history := initial ++ [give 7 30]
def final := history ++ [{repay 81 with time:=pos 9}]
def judge (x : Request) (ys := history) :=
  match refundCase x ys (pos 10) with
  | .due b m => some (b.key,b.debtor,b.creditor,b.units,m.credited,m.openAmount,m.extra)
  | _ => none

theorem returned :
    judge (file 0)=some (10,0,1,100,30,70,0) ∧
    judge (file 20)=some (10,0,1,80,30,50,0) ∧
    judge (file 20) initial=some (10,0,1,80,0,80,0) ∧
    judge (file 20) (history++[give 8 50])=some (10,0,1,80,80,0,0) ∧
    judge (file 20) (history++[give 8 51])=some (10,0,1,80,80,0,1) ∧
    judge (file 20) final=some (10,0,1,80,30,50,0) ∧
    refundCase (file 100) final (pos 10)=.notShown ∧
    refundCase (file 101) final (pos 10)=.conflicting ∧
    refundCase {file 0 with record:=none} final (pos 10)=.unverified ∧
    refundCase {file 0 with record:=some {record 0 with time:=pos 11}} final (pos 10)=.unverified ∧
    refundCase {file 0 with record:=some {record 0 with what:={(record 0).what with atExpense:=false}}}
       final (pos 10)=.notShown := by
  repeat' first | apply And.intro | rfl

def result (i : Inference) (a : Act) (r : Reading) :=
  (path i a final (pos 10) r .distinct).map fun z => (z.1.covered,z.1.canAsk,z.2)
def silence := {notice with notice:=none}
def beforeReceipt := {letter with time:=pos 1,what:={note with received:=pos 1}}
def barrier : Delay.Span := ⟨data.o.lot,⟨0,1⟩,pos 1,pos 3,true,false⟩

theorem stages :
    decision notice final (pos 3)=false ∧ decision notice final (pos 4)=true ∧
    Delay.openAt (residual notice final (pos 4)) 0 (pos 3)=true ∧
    Delay.openAt (residual notice final (pos 4)) 0 (pos 4)=false ∧
    result .indication notice .both=[(false,true,false)] ∧
    result .indication notice .economic=[(true,false,false)] ∧
    result .indication silence .both=[(false,true,true)] ∧
    result .automatic silence .both=[(false,true,false)] ∧
    refundCase {file 0 with a:=silence} final (pos 10)=.noNotice ∧
    decision {notice with c:=art {data with barriers:=[barrier]}} final (pos 4)=false ∧
    decision {notice with cause:=.unknown} final (pos 4)=false ∧
    decision {notice with notice:=some {letter with what:={note with toWhom:=5}}} final (pos 4)=false ∧
    decision {notice with notice:=some {letter with uid:=price.uid}} final (pos 4)=false ∧
    decision {notice with notice:=some beforeReceipt} final (pos 4)=false := by
  repeat' first | apply And.intro | rfl

def clash (x : Item Review) := refundCase {file 0 with record:=some x} final (pos 10)

theorem trace :
    clash {record 0 with what:={(record 0).what with receipt:=11}}=.conflicting ∧
    clash {record 0 with what:={(record 0).what with event:=42}}=.conflicting ∧
    clash {record 0 with uid:=letter.uid}=.conflicting ∧
    clash {record 0 with time:=pos 6}=.conflicting ∧
    clash {record 0 with time:=pos 4}=.conflicting ∧
    refundCase (file 0) (price::give 2 30::secondPart) (pos 10)=.conflicting ∧
    refundCase (file 0) (history++[give 7 30]) (pos 10)=.outside ∧
    refundCase {file 0 with initial:={price with uid:=8}} final (pos 10)=.outside ∧
    (review (art data) final (pos 10) .both .distinct).map
      (fun r => (r.sums.priceBack,r.sums.spent,r.gap,r.applied,r.actual,r.ideal))=
      some (30,111,81,81,6,6) := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Worth.Ending.Tests
