import Dogma.ChattelSaleWrit
import Dogma.ChattelOfficeTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Dogma.Redress.Chattel.Office.Purchase.Tests
open Chattel.Trials (a f)
open Office.Tests (w writ u out got received)
open Price.Queue.Tests (older younger two right shortPay both more)
open Exchange.Batch (Entries)
open Price.Queue (Circle Suit)

def first := {out with uid:=51}
def second := {got with uid:=53}
def events := [first,second]
def laterW := writ younger.sale.x
def later : Log :=
  [⟨51,5,u 2,.move ⟨30,7,81,20,2,20,7,.owner,true,false⟩⟩,
   ⟨53,5,u 3,.move ⟨30,7,81,20,20,7,7,.owner,true,false⟩⟩]
def early (ys : Entries) (r := Circle.rights) (m := Price.When.filing)
    (xs := events) (n := 3) := serve r m .pending f two ys older w xs (u n)
def late (ys : Entries) (r := Circle.rights) (m := Price.When.filing)
    (xs := later) := serve r m .pending f two ys younger laterW xs (u 3)

theorem priority :
    early both=received ∧ late both=none ∧
    early both .rights .filing events 2=some .held ∧
    early both .rights .filing events 1=some .ordered ∧
    early shortPay=none ∧ late shortPay=none ∧
    early shortPay .suits=none ∧ late shortPay .suits=received ∧
    late shortPay .suits .filing events=none ∧
    early both .rights .filing later=none ∧
    early more .rights .filing=none ∧ early more .rights .judgment=received ∧
    late more .suits .filing=received ∧ late more .suits .judgment=none := by
  repeat' first | apply And.intro | rfl

def laterCash := {Price.Tests.add with uid:=54,time:=u 4}
theorem operation :
    early more .rights .judgment [out,got]=none ∧
    early more .rights .judgment [first,got]=received ∧
    early both .rights .judgment [{first with uid:=right.uid},second]=none ∧
    early both .rights .judgment [first,{second with uid:=31}]=none ∧
    early both .rights .judgment [first,{second with uid:=31}] 2=some .held ∧
    early (both++[laterCash])=received ∧
    early (both++[laterCash]) .rights .filing events 4=none ∧
    serve .rights .filing .pending f two both older laterW events (u 3)=none ∧
    serve .rights .filing .pending f two both younger w events (u 3)=none := by
  repeat' first | apply And.intro | rfl

def note (s : Suit) (n : Nat) := {s with ask:={s.ask with suit:={s.ask.suit with completed:=some (u n)}}}
def joined (ss : List Suit) (s := older) (n := 3) :=
  serve .rights .filing .pending f ss both s w events (u n)
theorem rival :
    joined [older,note younger 1]=none ∧
    joined [note younger 1,older]=none ∧
    joined [older,note younger 1] older 0=some .ordered ∧
    joined [older,note younger 2] older 1=some .ordered ∧
    joined [older,note younger 3] older 2=some .held ∧
    joined [older,note younger 3]=none ∧
    joined [older,note younger 4]=received ∧
    joined [older,note younger 4] older 4=none ∧
    joined [note older 2,younger] (note older 2)=none ∧
    joined [note older 3,younger] (note older 3)=none ∧
    joined [younger,older]=received := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Chattel.Office.Purchase.Tests
