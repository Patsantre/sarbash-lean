import Dogma.ChattelPriority
import Dogma.ChattelPriceTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Redress.Chattel.Price.Queue.Tests
open Chattel.Trials (a b late req f)
open Price.Tests (cash sale add)
open Exchange (sent)

def contract (c : Claim) := {c with debt:={c.debt with deal:=5}}
def older : Suit := ⟨sale,req a⟩
def other (c : Claim) : Suit :=
  ⟨⟨contract c,{cash with debtor:=7,deal:=5,key:=45},1,{}⟩,req (contract c)⟩
def younger := other late
def two := [older,younger]
def left (n : Nat) := sent cash n 31 ⟨8,2⟩
def right := sent younger.sale.price 100 33 ⟨8,3⟩
def shortPay := [left 99,right]
def more := shortPay++[add]
def both := [left 100,right]
def issue (s : Suit) (xs : Exchange.Batch.Entries) (r : Circle) (m := When.filing) :=
  give r m .pending f two xs s

theorem circles :
    legal .filing f two shortPay=true ∧
    field .rights .filing f two shortPay=[a,contract late] ∧
    field .suits .filing f two shortPay=[contract late] ∧
    issue older shortPay .rights=none ∧ issue younger shortPay .rights=none ∧
    issue older shortPay .suits=none ∧ issue younger shortPay .suits=some .creation ∧
    issue older more .suits=none ∧ issue younger more .suits=some .creation ∧
    issue older more .rights .judgment=some .creation ∧ issue younger more .rights .judgment=none ∧
    issue older more .suits .judgment=some .creation ∧ issue younger more .suits .judgment=none ∧
    issue older both .rights=some .creation ∧ issue younger both .rights=none := by
  repeat' first | apply And.intro | rfl

theorem collisions :
    give .suits .filing .pending f [younger,older] shortPay younger=some .creation ∧
    legal .filing f two [left 99,{right with uid:=31}]=false ∧
    legal .filing f two [left 99,{right with time:=⟨8,2⟩}]=false ∧
    legal .filing f two [left 99,{right with deal:=4}]=false ∧
    legal .filing f two [left 99,{right with what:={right.what with giver:=6}}]=false ∧
    legal .filing f two [left 99,{right with deal:=9}]=false ∧
    legal .filing f two [left 99,right,Price.Tests.take]=false ∧
    legal .filing f [older,older] [left 99]=false ∧
    legal .filing f two [left 100,{right with what:={right.what with units:=101}}]=false := by
  repeat' first | apply And.intro | rfl

theorem filed :
    give .rights .filing .pending f [older,other b] both (other b)=none ∧
    give .rights .filing .impossible f [older,other b] both (other b)=some .suit ∧
    give .rights .filing .impossible f [older,other b] both older=none ∧
    give .rights .filing .impossible f two both older=some .creation := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Chattel.Price.Queue.Tests
